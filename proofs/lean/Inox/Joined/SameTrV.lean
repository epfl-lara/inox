/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Data
public import Inox.Lowered.CanonK
public import Inox.NormalFormK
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
# Values that are the same in Logos are equal for the semantics

First-order values of a type of the query are the same value of Logos exactly when they have the same
normal form for the equality of the semantics (`trV_canonD`), at every type: Logos compares sets by
their members and maps by their lookups, as the semantics does.
-/

namespace Inox.Joined

open Inox.Semantics Inox.Lowered Inox.Bridge
open Inox.Encoded (IsPrim)
open Logos
open Smtm
open Classical

set_option linter.unusedSectionVars false
variable [Inox.Bridge.FunTyping] [Inox.Bridge.FunCodes]

/-- A lookup in a map of first-order values is a first-order value. -/
theorem foV_clsVal {d v : Value} {es : List MapEntry} (hd : FoV d)
    (h : ∀ a b, MapEntry.MapEntry a b ∈ es → FoV a ∧ FoV b) : FoV (clsVal d (keyCls v es)) := by
  simp only [clsVal]
  cases hc : (keyCls v es).head? with
  | none => exact hd
  | some e =>
    obtain ⟨a, b⟩ := e
    exact (h a b (mem_keyCls.mp (List.mem_of_mem_head? hc)).1).2

open Smtm in
/-- Strings of characters of nonnegative codes that are the same SMT values are the same. -/
theorem pack_string_inj : ∀ {xs ys : List Int}, (∀ c ∈ xs, 0 ≤ c) → (∀ c ∈ ys, 0 ≤ c) →
    native_pack_string (xs.map Int.toNat) = native_pack_string (ys.map Int.toNat) → xs = ys
  | [], [], _, _, _ => rfl
  | [], _ :: _, _, _, h | _ :: _, [], _, _, h => by
    simp [native_pack_string, native_pack_seq] at h
  | x :: xs, y :: ys, hx, hy, h => by
    simp only [native_pack_string, List.map_cons, native_pack_seq, SmtSeq.cons.injEq,
      SmtValue.Char.injEq] at h
    have h1 := hx x (.head _)
    have h2 := hy y (.head _)
    have e : x.toNat = y.toNat := by simpa using h.1
    rw [show x = y by omega, pack_string_inj (fun c hc => hx c (.tail _ hc))
      (fun c hc => hy c (.tail _ hc)) h.2]

/-- A lookup by the values of Logos finds the first entry of the class of the key, where the keys
that are the same in Logos are of one class. -/
theorem getE_cls {D : List Data} {d k : Value} : ∀ {es : List MapEntry},
    (∀ e ∈ es, (trV D (entKey e) = trV D k ↔ canonD (entKey e) = canonD k)) →
      getE D d k es = clsVal d (keyCls (canonD k) es)
  | [], _ => rfl
  | .MapEntry a b :: es, h => by
    have ih := getE_cls (d := d) fun e he => h e (.tail _ he)
    have h1 := h _ (.head _)
    simp only [entKey] at h1
    by_cases hk : canonD a = canonD k
    · simp [getE, entKey, entVal, h1.mpr hk, keyCls, entryKey, hk, clsVal, entryVal]
    · simp only [getE, entKey, mt h1.mp hk, ite_false, ih]
      simp [keyCls, entryKey, hk]

/-! ## Lookups by the classes of a normal form -/

/-- A lookup in a map of first-order values is a first-order value, whatever the classes of its
keys. -/
theorem foV_clsValN {nf : Value → Value} {d v : Value} {es : List MapEntry} (hd : FoV d)
    (h : ∀ a b, MapEntry.MapEntry a b ∈ es → FoV a ∧ FoV b) : FoV (clsVal d (keyCls v es nf)) := by
  simp only [clsVal]
  cases hc : (keyCls v es nf).head? with
  | none => exact hd
  | some e =>
    obtain ⟨a, b⟩ := e
    exact (h a b (mem_keyCls.mp (List.mem_of_mem_head? hc)).1).2

theorem keyCls_nilN {nf : Value → Value} {v : Value} {es : List MapEntry}
    (h : ∀ a b, MapEntry.MapEntry a b ∈ es → nf a ≠ v) : keyCls v es nf = [] := by
  simp only [keyCls, List.filter_eq_nil_iff, decide_eq_true_eq]
  rintro ⟨a, b⟩ hm
  exact h a b hm

/-- A lookup by the values of Logos finds the first entry of the class of the key for `canonK`,
where the keys that are the same in Logos are of one class. -/
theorem getE_clsK {D : List Data} {d k : Value} : ∀ {es : List MapEntry},
    (∀ e ∈ es, (trV D (entKey e) = trV D k ↔ canonK (entKey e) = canonK k)) →
      getE D d k es = clsVal d (keyCls (canonK k) es canonK)
  | [], _ => rfl
  | .MapEntry a b :: es, h => by
    have ih := getE_clsK (d := d) fun e he => h e (.tail _ he)
    have h1 := h _ (.head _)
    simp only [entKey] at h1
    by_cases hk : canonK a = canonK k
    · simp [getE, entKey, entVal, h1.mpr hk, keyCls, entryKey, hk, clsVal, entryVal]
    · simp only [getE, entKey, mt h1.mp hk, ite_false, ih]
      simp [keyCls, entryKey, hk]

/-- A lookup in normal forms for `canonK` finds the first entry of the class of the key. -/
theorem lookupC_clsK (v d : Value) : ∀ es : List MapEntry,
    lookupC (canonKE es) v (canonK d) = canonK (clsVal d (keyCls v es canonK))
  | [] => rfl
  | .MapEntry k b :: es => by
    simp only [canonKE, lookupC, lookupC_clsK v d es]
    by_cases h : canonK k = v <;> simp [h, keyCls, entryKey, entryVal, clsVal]

/-- Maps over keys that are not compared key by key have the same normal form for `canonK` exactly
when their defaults and their lookups of each class of keys have. -/
theorem canonK_map_cls {A B A' B' : Ty} {xs ys : List MapEntry} {d e : Value}
    (hk : finTag (erase A) = false) (hk' : finTag (erase A') = false) :
    canonK (.MapV A B xs d) = canonK (.MapV A' B' ys e) ↔ canonK d = canonK e ∧
      ∀ v, canonK (clsVal d (keyCls v xs canonK)) = canonK (clsVal e (keyCls v ys canonK)) := by
  simp only [canonK_map_inf hk hk', lookupC_clsK]

/-! ## The keys of maps compared key by key -/

theorem finTag_of_finKey {D : List Data} {A : Ty} (hA : FragTy D A) (h : finKey (trT D A) = true) :
    finTag A = true := by
  cases A with
  | BooleanType | BVType _ _ => rfl
  | ADTType s args =>
    cases args with
    | nil => revert h; simp only [trT]; split <;> simp [finKey]
    | cons _ _ => simp [trT, finKey] at h
  | TupleType Ts => revert h; simp only [trT]; split <;> simp [finKey]
  | _ => first | exact absurd hA id | simp [trT, finKey] at h

theorem finTag_of_keyInf {D : List Data} {A : Ty} (h : KeyInf D A) : finTag A = false := by
  cases A <;> first | rfl | simp [KeyInf, trT, infSort] at h

theorem mem_tagKeys {D : List Data} {u : Value} {A : Ty} (hA : finTag A = true) (hu : HasV D u A) :
    u ∈ tagKeys A := by
  cases A with
  | BooleanType =>
    obtain ⟨b, rfl⟩ := hasV_bool hu
    cases b <;> simp [tagKeys]
  | BVType s w =>
    obtain ⟨x, rfl, -, h0, hx⟩ := hasV_bv hu
    simp only [tagKeys, List.mem_map, List.mem_range, Value.BVV.injEq, true_and]
    refine ⟨x.toNat, ?_, by simp only [Int.ofNat_eq_natCast]; omega⟩
    have : ((x.toNat : Nat) : Int) < ((2 ^ w.toNat : Nat) : Int) := by
      rw [Int.toNat_of_nonneg h0]; push_cast; exact hx
    exact_mod_cast this
  | CharType | RoundingModeType | FPType _ _ => cases u <;> exact absurd hu id
  | _ => simp [finTag] at hA

theorem hasV_tagKeys {D : List Data} {u : Value} {A : Ty} (hA : FragTy D A) (hu : u ∈ tagKeys A) :
    HasV D u A := by
  cases A with
  | BooleanType =>
    simp only [tagKeys, List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl <;> trivial
  | BVType s w =>
    simp only [FragTy] at hA
    simp only [tagKeys, List.mem_map, List.mem_range] at hu
    obtain ⟨i, hi, rfl⟩ := hu
    exact hasV_bv_of hA (Int.natCast_nonneg i) (by simp only [Int.ofNat_eq_natCast]; exact_mod_cast hi)
  | CharType | RoundingModeType | FPType _ _ => exact absurd hA id
  | _ => simp [tagKeys] at hu

/-- Each SMT value of the sort of a Boolean or bit-vector type is that of one of its tag keys. -/
theorem tagKeys_onto {D : List Data} {A : Ty} (hA : FragTy D A) (hT : finTag A = true)
    {x : SmtValue} (hx : __smtx_typeof_value x = trT D A) : ∃ κ ∈ tagKeys A, trV D κ = x := by
  cases A with
  | BooleanType =>
    have := mem_keysOf (T := .Bool) rfl (by simpa [trT] using hx)
    simp only [keysOf, List.mem_cons, List.not_mem_nil, or_false] at this
    rcases this with rfl | rfl
    · exact ⟨.BoolV false, by simp [tagKeys], rfl⟩
    · exact ⟨.BoolV true, by simp [tagKeys], rfl⟩
  | BVType s w =>
    simp only [FragTy] at hA
    have := mem_keysOf (T := .BitVec w.toNat) rfl (by simpa [trT] using hx)
    simp only [keysOf, List.mem_map, List.mem_range] at this
    obtain ⟨i, hi, rfl⟩ := this
    refine ⟨.BVV s w (Int.ofNat i), ?_, ?_⟩
    · simp only [tagKeys, List.mem_map, List.mem_range]; exact ⟨i, hi, rfl⟩
    · have hw : SmtEval.native_nat_to_int w.toNat = w := Int.toNat_of_nonneg (by omega)
      simp only [trV, hw]
  | CharType | RoundingModeType | FPType _ _ => exact absurd hA id
  | _ => simp [finTag] at hT

theorem canonK_tagKeys {A : Ty} {u : Value} (hu : u ∈ tagKeys A) : canonK u = u := by
  cases A <;> simp only [tagKeys, KeyCount.fpKeys, List.mem_cons, List.not_mem_nil, or_false,
    List.mem_map] at hu <;>
    first | (rcases hu with rfl | rfl | rfl | rfl | rfl <;> rfl) | (obtain ⟨_, _, rfl⟩ := hu; rfl)

/-- Keys of a type compared key by key are the same value of Logos exactly when they are the same
value. -/
theorem trV_canonK_key {D : List Data} {a b : Value} {A : Ty} (hA : finTag A = true)
    (ha : HasV D a A) (hb : HasV D b A) : trV D a = trV D b ↔ canonK a = canonK b := by
  rw [canonK_tagKeys (mem_tagKeys hA ha), canonK_tagKeys (mem_tagKeys hA hb)]
  cases A with
  | BooleanType =>
    obtain ⟨x, rfl⟩ := hasV_bool ha
    obtain ⟨y, rfl⟩ := hasV_bool hb
    simp [trV]
  | BVType s w =>
    obtain ⟨x, rfl, -⟩ := hasV_bv ha
    obtain ⟨y, rfl, -⟩ := hasV_bv hb
    simp [trV]
  | CharType | RoundingModeType | FPType _ _ => cases a <;> exact absurd ha id
  | _ => simp [finTag] at hA

/-- Two maps of a type over keys of a listed finite sort are the same SMT value exactly when they
give every key of the type the same value. -/
theorem trV_map_fin_iff {D : List Data} (hD : DataOk D) {A B : Ty} {xs ys : List MapEntry}
    {d e : Value} (hA : FragTy D A) (hk : KeyFin D A B) (hd : HasV D d B) (he : HasV D e B)
    (hxs : ∀ x ∈ xs, HasV D (entKey x) A ∧ HasV D (entVal x) B)
    (hys : ∀ y ∈ ys, HasV D (entKey y) A ∧ HasV D (entVal y) B) :
    trV D (.MapV A B xs d) = trV D (.MapV A B ys e) ↔
      ∀ u, HasV D u A → trV D (getE D d u xs) = trV D (getE D e u ys) := by
  refine ⟨fun h u hu => ?_, fun h => trV_map_ext hD hA (.inr hk) hd he hxs hys
    (fun hI => absurd hk.1 (by rw [hI.finKey]; exact Bool.false_ne_true)) h⟩
  have hdo := agrees_trV hD default d B hd
  have heo := agrees_trV hD default e B he
  have hxc := entries_canonical hD default hxs
  have hyc := entries_canonical hD default hys
  have hz := default_table_canonical default hk.1 hk.2
  simp only [trV, erase_frag hA, SmtValue.Map.injEq] at h
  rw [mapV_fin hk.1, mapV_fin hk.1, hdo.1, heo.1] at h
  have := tableOf_inj default hz
    (fun x _ => lookupE_ok (P := fun v => __smtx_value_canonical default v = true) hdo.2
      fun p hp => (hxc p hp).2)
    (fun x _ => lookupE_ok (P := fun v => __smtx_value_canonical default v = true) heo.2
      fun p hp => (hyc p hp).2) h (trV D u) (mem_keysOf hk.1 (agrees_trV hD default u A hu).1)
  rw [trV_getE, trV_getE]
  exact this

/-! ## Values that are the same in Logos -/

/-- First-order values of a type of the query are the same value of Logos exactly when they have
the same normal form for the equality of the semantics, which compares maps over Booleans and
bit-vectors key by key (`canonK`). -/
theorem trV_canonK {D : List Data} (hD : DataOk D) {v v' : Value} {T : Ty} (h1 : HasV D v T)
    (h2 : HasV D v' T) (f1 : FoV v) (f2 : FoV v') : trV D v = trV D v' ↔ canonK v = canonK v' := by
  suffices h : ∀ s v v' T, sizeOf v < s → sizeOf v' < s → HasV D v T → HasV D v' T → FoV v → FoV v' →
      (trV D v = trV D v' ↔ canonK v = canonK v') from
    h _ v v' T (Nat.lt_succ_of_le (Nat.le_max_left _ _))
      (Nat.lt_succ_of_le (Nat.le_max_right _ _)) h1 h2 f1 f2
  clear h1 h2 f1 f2
  intro s
  induction s with
  | zero => intro _ _ _ h; omega
  | succ s ih =>
  have hl : ∀ (vs vs' : List Value) (Ts : List Ty), (∀ x ∈ vs, sizeOf x < s) →
      (∀ x ∈ vs', sizeOf x < s) → HasVs D vs Ts → HasVs D vs' Ts → (∀ x ∈ vs, FoV x) → (∀ x ∈ vs', FoV x) →
      (vs.map (trV D) = vs'.map (trV D) ↔ canonKs vs = canonKs vs') := by
    intro vs
    induction vs with
    | nil =>
      intro vs' Ts _ _ h1 h2 _ _
      cases Ts <;> cases vs' <;> simp_all [HasVs, canonKs]
    | cons v vs ihv =>
      intro vs' Ts hs hs' h1 h2 f1 f2
      cases Ts with
      | nil => simp [HasVs] at h1
      | cons T Ts =>
      cases vs' with
      | nil => simp [HasVs] at h2
      | cons v' vs' =>
      simp only [HasVs] at h1 h2
      simp only [List.map_cons, List.cons.injEq, canonKs]
      exact and_congr (ih v v' T (hs v (.head _)) (hs' v' (.head _)) h1.1 h2.1 (f1 v (.head _)) (f2 v' (.head _)))
        (ihv vs' Ts (fun x hx => hs x (.tail _ hx)) (fun x hx => hs' x (.tail _ hx)) h1.2 h2.2 (fun x hx => f1 x (.tail _ hx))
          fun x hx => f2 x (.tail _ hx))
  intro v v' T hs hs' h1 h2 f1 f2
  cases T with
  | MapType A B =>
    obtain ⟨A1, B1, xs, d, rfl, hA1, -, hA, -, hk, hd, hxs⟩ := hasV_map h1
    obtain ⟨A2, B2, ys, e, rfl, hA2, -, -, -, -, he, hys⟩ := hasV_map h2
    obtain ⟨fd, fx⟩ := foV_map f1
    obtain ⟨fe, fy⟩ := foV_map f2
    have szK : ∀ {zs : List MapEntry} {A B : Ty} {f : Value}, sizeOf (Value.MapV A B zs f) < s + 1 →
        ∀ z ∈ zs, sizeOf (entKey z) < s := fun h z hz => by
      have hz := List.sizeOf_lt_of_mem hz
      simp only [Value.MapV.sizeOf_spec] at h
      obtain ⟨a, b⟩ := z
      simp only [MapEntry.MapEntry.sizeOf_spec] at hz
      simp only [entKey]
      omega
    have fK : ∀ {zs : List MapEntry}, (∀ a b, MapEntry.MapEntry a b ∈ zs → FoV a ∧ FoV b) →
        ∀ z ∈ zs, FoV (entKey z) := fun h z hz => by
      obtain ⟨a, b⟩ := z; exact (h a b hz).1
    have hks : ∀ z ∈ xs ++ ys, HasV D (entKey z) A ∧ FoV (entKey z) ∧ sizeOf (entKey z) < s := by
      intro z hz
      rcases List.mem_append.mp hz with hz | hz
      · exact ⟨(hxs z hz).1, fK fx z hz, szK hs z hz⟩
      · exact ⟨(hys z hz).1, fK fy z hz, szK hs' z hz⟩
    rw [trV_map_retag (B := B) xs d hA1 hA, trV_map_retag (B := B) ys e hA2 hA]
    rcases hk with hI | hF
    · -- keys of an infinite sort: maps are compared by their defaults and their entries
      have hT := finTag_of_keyInf hI
      have hkk : ∀ z ∈ xs ++ ys, ∀ z' ∈ xs ++ ys,
          (trV D (entKey z) = trV D (entKey z') ↔ canonK (entKey z) = canonK (entKey z')) :=
        fun z hz z' hz' => ih _ _ A (hks z hz).2.2 (hks z' hz').2.2 (hks z hz).1 (hks z' hz').1
          (hks z hz).2.1 (hks z' hz').2.1
      have hlk : ∀ z ∈ xs ++ ys,
          (trV D (getE D d (entKey z) xs) = trV D (getE D e (entKey z) ys) ↔
            canonK (clsVal d (keyCls (canonK (entKey z)) xs canonK)) =
              canonK (clsVal e (keyCls (canonK (entKey z)) ys canonK))) := by
        intro z hz
        obtain ⟨gx, sx⟩ := getE_props (k := entKey z) hd hxs A1 B1
        obtain ⟨gy, sy⟩ := getE_props (k := entKey z) he hys A2 B2
        have ex := getE_clsK (d := d) fun x hx => hkk x (List.mem_append_left _ hx) z hz
        have ey := getE_clsK (d := e) fun y hy => hkk y (List.mem_append_right _ hy) z hz
        rw [ex] at gx sx ⊢
        rw [ey] at gy sy ⊢
        exact ih _ _ B (by omega) (by omega) gx gy (foV_clsValN fd fx) (foV_clsValN fe fy)
      have hde := ih d e B (by simp only [Value.MapV.sizeOf_spec] at hs; omega)
        (by simp only [Value.MapV.sizeOf_spec] at hs'; omega) hd he fd fe
      rw [trV_map_eq hD hA hI hd he hxs hys, canonK_map_cls (by rw [hA1]; exact hT)
        (by rw [hA2]; exact hT), hde]
      refine and_congr_right fun hd0 => ⟨fun h v => ?_, fun h z hz => (hlk z hz).mpr (h _)⟩
      by_cases hv : ∃ z ∈ xs ++ ys, canonK (entKey z) = v
      · obtain ⟨z, hz, rfl⟩ := hv
        exact (hlk z hz).mp (h z hz)
      · rw [keyCls_nilN fun a b hm e => hv ⟨_, List.mem_append_left _ hm, e⟩,
          keyCls_nilN fun a b hm e => hv ⟨_, List.mem_append_right _ hm, e⟩]
        exact hd0
    · -- keys of a listed finite sort: maps are compared key by key
      have hT := finTag_of_finKey hA hF.1
      rw [trV_map_fin_iff hD hA hF hd he hxs hys,
        canonK_map_fin (by rw [hA1]; exact hT) (hA2.trans hA1.symm), hA1]
      have hlk : ∀ u, HasV D u A →
          (trV D (getE D d u xs) = trV D (getE D e u ys) ↔
            lookupC (canonKE xs) u (canonK d) = lookupC (canonKE ys) u (canonK e)) := by
        intro u hu
        obtain ⟨gx, sx⟩ := getE_props (k := u) hd hxs A1 B1
        obtain ⟨gy, sy⟩ := getE_props (k := u) he hys A2 B2
        have hcu := canonK_tagKeys (mem_tagKeys hT hu)
        have ex := getE_clsK (d := d) (k := u) fun x hx => trV_canonK_key hT (hxs x hx).1 hu
        have ey := getE_clsK (d := e) (k := u) fun y hy => trV_canonK_key hT (hys y hy).1 hu
        rw [hcu] at ex ey
        rw [lookupC_clsK, lookupC_clsK, ← ex, ← ey]
        exact ih _ _ B (by omega) (by omega) gx gy (ex ▸ foV_clsValN fd fx) (ey ▸ foV_clsValN fe fy)
      exact ⟨fun h u hu => (hlk u (hasV_tagKeys hA hu)).mp (h u (hasV_tagKeys hA hu)),
        fun h u hu => (hlk u hu).mpr (h u (mem_tagKeys hT hu))⟩
  | IntegerType =>
    cases v <;> simp only [HasV] at h1
    cases v' <;> simp only [HasV] at h2
    simp [trV, canonK]
  | BooleanType =>
    cases v <;> simp only [HasV] at h1
    cases v' <;> simp only [HasV] at h2
    simp [trV, canonK]
  | RealType =>
    cases v <;> simp only [HasV] at h1
    cases v' <;> simp only [HasV] at h2
    obtain ⟨q, rfl, rfl⟩ := h1
    obtain ⟨q', rfl, rfl⟩ := h2
    simp only [trV, ratOf_num_den, canonK, Value.RealV.injEq]
    constructor
    · intro h
      have hq : q = q' := by simpa [SmtEval.native_rat_to_real] using h
      simp [hq]
    · rintro ⟨hn, hd⟩
      rw [show q = q' from Rat.ext hn (by exact_mod_cast hd)]
  | StringType =>
    cases v <;> simp only [HasV] at h1
    cases v' <;> simp only [HasV] at h2
    simp only [canonK, Value.StringV.injEq]
    refine ⟨fun h => ?_, fun h => by rw [h]⟩
    simp only [trV, Smtm.SmtValue.Seq.injEq] at h
    exact pack_string_inj (fun c hc => (h1 c hc).1) (fun c hc => (h2 c hc).1) h
  | BVType sg w =>
    cases v <;> simp only [HasV] at h1
    cases v' <;> simp only [HasV] at h2
    obtain ⟨rfl, rfl, -⟩ := h1
    obtain ⟨rfl, rfl, -⟩ := h2
    simp [trV, canonK]
  | ADTType s args =>
    cases args with
    | cons _ _ => cases v <;> simp [HasV] at h1
    | nil =>
    cases v <;> simp only [HasV] at h1
    cases v' <;> simp only [HasV] at h2
    rename_i c tps vs c' tps' vs'
    obtain ⟨rfl, d, i, fs, hc, hd, hvs⟩ := h1
    obtain ⟨rfl, d', i', fs', hc', hd', hvs'⟩ := h2
    have hln := (hasVs_iff.mp hvs).length_eq
    have hln' := (hasVs_iff.mp hvs').length_eq
    simp only [List.length_map] at hln hln'
    rw [trV_adt_eq hD hc hc' hln hln']
    simp only [canonK, Value.ADTV.injEq, true_and]
    refine and_congr_right fun e => ?_
    subst e
    rw [hc] at hc'
    cases hc'
    simp only [Value.ADTV.sizeOf_spec] at hs hs'
    exact hl vs vs' _ (fun x hx => by have := List.sizeOf_lt_of_mem hx; omega)
        (fun x hx => by have := List.sizeOf_lt_of_mem hx; omega) hvs hvs'
      (foV_adt f1) (foV_adt f2)
  | TupleType Ts =>
    cases v <;> simp only [HasV] at h1
    cases v' <;> simp only [HasV] at h2
    rename_i vs vs'
    simp only [Value.TupleV.sizeOf_spec] at hs hs'
    rw [trV_tuple_eq hD h1.1 (hasVs_iff.mp h1.2) (hasVs_iff.mp h2.2)]
    simpa only [canonK, Value.TupleV.injEq] using
      hl vs vs' _ (fun x hx => by have := List.sizeOf_lt_of_mem hx; omega)
        (fun x hx => by have := List.sizeOf_lt_of_mem hx; omega) h1.2 h2.2
        (foV_tuple f1) (foV_tuple f2)
  | SetType E =>
    cases v <;> simp only [HasV] at h1
    cases v' <;> simp only [HasV] at h2
    rename_i B xs B' ys
    obtain ⟨hB, ⟨hA, -⟩, hx⟩ := h1
    obtain ⟨hB', -, hy⟩ := h2
    replace hx := hasVall_iff.mp hx
    replace hy := hasVall_iff.mp hy
    simp only [Value.SetV.sizeOf_spec] at hs hs'
    have hi : ∀ x ∈ xs, ∀ y ∈ ys, (trV D x = trV D y ↔ canonK x = canonK y) := fun x hxm y hym =>
      ih x y E (by have := List.sizeOf_lt_of_mem hxm; omega)
        (by have := List.sizeOf_lt_of_mem hym; omega) (hx x hxm) (hy y hym)
        (foV_set f1 x hxm) (foV_set f2 y hym)
    rw [trV_retag xs hB hA, trV_retag ys hB' hA, trV_set_eq hD hA hx hy, canonK_set_eq]
    constructor
    · refine fun h => ⟨fun x hxm => ?_, fun y hym => ?_⟩
      · obtain ⟨y, hym, e⟩ := List.mem_map.mp ((h _).mp (List.mem_map_of_mem hxm))
        exact ⟨y, hym, ((hi x hxm y hym).mp e.symm).symm⟩
      · obtain ⟨x, hxm, e⟩ := List.mem_map.mp ((h _).mpr (List.mem_map_of_mem hym))
        exact ⟨x, hxm, (hi x hxm y hym).mp e⟩
    · rintro ⟨h1, h2⟩ w
      constructor <;> intro hw <;> obtain ⟨x, hxm, rfl⟩ := List.mem_map.mp hw
      · obtain ⟨y, hym, e⟩ := h1 x hxm
        exact List.mem_map.mpr ⟨y, hym, ((hi x hxm y hym).mpr e.symm).symm⟩
      · obtain ⟨y, hym, e⟩ := h2 x hxm
        exact List.mem_map.mpr ⟨y, hym, (hi y hym x hxm).mpr e⟩
  | FunctionType As B =>
    cases v <;> simp only [HasV] at h1
    cases f1 with | prim h => simp [IsPrim] at h
  | _ => cases v <;> simp [HasV] at h1

/-- First-order values of a type of the query without maps over Booleans or bit-vectors are the
same value of Logos exactly when they have the same normal form `canonD`. -/
theorem trV_canonD {D : List Data} (hD : DataOk D) {v v' : Value} {T : Ty} (h1 : HasV D v T)
    (h2 : HasV D v' T) (f1 : FoV v) (f2 : FoV v') (n1 : noFin v = true) (n2 : noFin v' = true) :
    trV D v = trV D v' ↔ canonD v = canonD v' := by
  rw [← canonK_eq_canonD n1, ← canonK_eq_canonD n2]
  exact trV_canonK hD h1 h2 f1 f2

/-- The keys and the values of a map of Logos are of types that the semantics compares. -/
theorem hasV_eqTys {D : List Data} {A B A' B' : Ty} {es : List MapEntry} {d : Value}
    (h : HasV D (.MapV A' B' es d) (.MapType A B)) : EqTy D A ∧ EqTy D B := by
  simp only [HasV] at h
  exact ⟨h.2.2.2.2.1.2.1, h.2.2.2.2.1.2.2.1⟩

private theorem forall₂_mem_left {α β : Type} {R : α → β → Prop} {xs : List α} {ys : List β}
    (h : List.Forall₂ R xs ys) {x : α} (hx : x ∈ xs) : ∃ y ∈ ys, R x y := by
  induction h with
  | nil => cases hx
  | cons h _ ih =>
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨_, .head _, h⟩
    · obtain ⟨y, hy, r⟩ := ih hx; exact ⟨y, .tail _ hy, r⟩

private theorem foV_hasV_k {D : List Data} : ∀ (k : Nat) (a : Value) (T : Ty), sizeOf a < k →
    EqTy D T → HasV D a T → FoV a
  | 0, _, _, h, _, _ => by omega
  | k + 1, a, T, hka, hE, ha => by
    rcases fragTy_cases (hasV_fragTy ha) with
      rfl | rfl | rfl | ⟨sg, w, _, rfl⟩ | rfl | ⟨d, hd, rfl⟩ | ⟨A, hA, rfl⟩ | ⟨A, B, _, _, _, rfl⟩ |
        ⟨As, B, rfl⟩ | ⟨Ts, rfl⟩
    · obtain ⟨i, rfl⟩ := hasV_int ha; exact .prim rfl
    · obtain ⟨i, rfl⟩ := hasV_bool ha; exact .prim rfl
    · obtain ⟨p, rfl⟩ := hasV_real ha; exact .prim rfl
    · obtain ⟨x, rfl, _⟩ := hasV_bv ha; exact .prim rfl
    · cases a <;> try no_hasV ha
      exact .prim rfl
    · obtain ⟨c, xs, d1, i, fs, rfl, hc, hs, hxs⟩ := hasV_data ha
      refine .adt fun x hx => ?_
      obtain ⟨U, hU, hxU⟩ := forall₂_mem_left hxs hx
      refine foV_hasV_k k x U (by
        have h1 := List.sizeOf_lt_of_mem hx
        simp only [Value.ADTV.sizeOf_spec] at hka
        omega) ?_ hxU
      have hFD := hE.2.resolve_left id
      obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hU
      have hdm := (findCtor_spec hc).1
      have hcm := (findCtor_spec hc).2
      have hn : d1.name ∈ foNames D := by
        have := hFD.2
        simp only [FoIn] at this
        rw [hs]; exact this
      have hfo := hFD.1 _ hdm hn (c, fs) (List.mem_of_getElem? hcm) f hf
      exact ⟨hfo.1, .inr ⟨hFD.1, hfo.2⟩⟩
    · obtain ⟨Ba, xs, rfl, -, -, hxs⟩ := hasV_set ha
      refine .set fun x hx => foV_hasV_k k x A (by
        have h1 := List.sizeOf_lt_of_mem hx
        simp only [Value.SetV.sizeOf_spec] at hka
        omega) ⟨by simpa only [Fo] using hE.1, hE.2.imp (by simp only [Flat]; exact id)
          (fun h => ⟨h.1, by simpa only [FoIn] using h.2⟩)⟩ (hxs x hx)
    · obtain ⟨A1, B1, xs, d, rfl, -, -, -, -, -, hd, hes⟩ := hasV_map ha
      have hEq := hasV_eqTys ha
      simp only [Value.MapV.sizeOf_spec] at hka
      refine .map (foV_hasV_k k d B (by omega) hEq.2 hd) (fun a b hm => ?_) fun a b hm => ?_ <;>
        have h1 := List.sizeOf_lt_of_mem hm <;> simp only [MapEntry.MapEntry.sizeOf_spec] at h1
      · exact foV_hasV_k k a A (by omega) hEq.1 (hes _ hm).1
      · exact foV_hasV_k k b B (by omega) hEq.2 (hes _ hm).2
    · exact absurd hE.1 id
    · obtain ⟨xs, rfl, hxs⟩ := hasV_tuple ha
      refine .tuple fun x hx => ?_
      obtain ⟨U, hU, hxU⟩ := forall₂_mem_left hxs hx
      exact foV_hasV_k k x U (by
        have h1 := List.sizeOf_lt_of_mem hx
        simp only [Value.TupleV.sizeOf_spec] at hka
        omega) (eqTy_tuple hE U hU) hxU

theorem noFins_iff : ∀ {xs : List Value}, noFins xs = true ↔ ∀ x ∈ xs, noFin x = true
  | [] => by simp [noFins]
  | x :: xs => by simp [noFins, noFins_iff (xs := xs)]

theorem noFinE_iff : ∀ {es : List MapEntry},
    noFinE es = true ↔ ∀ e ∈ es, noFin (entKey e) = true ∧ noFin (entVal e) = true
  | [] => by simp [noFinE]
  | .MapEntry k v :: es => by
    simp only [noFinE, Bool.and_eq_true, noFinE_iff, List.forall_mem_cons, entKey, entVal, and_assoc]

theorem finFrees_iff {dt : Bool} : ∀ {Ts : List Ty},
    finFrees dt Ts = true ↔ ∀ T ∈ Ts, finFree dt T = true
  | [] => by simp [finFrees]
  | T :: Ts => by simp only [finFrees, Bool.and_eq_true, finFrees_iff, List.forall_mem_cons]

private theorem noFin_hasV_k {D : List Data} {dt : Bool} (hD : dt = true → dataFinFree D = true) :
    ∀ (k : Nat) (a : Value) (T : Ty), sizeOf a < k → finFree dt T = true → HasV D a T →
      noFin a = true
  | 0, _, _, h, _, _ => by omega
  | k + 1, a, T, hka, hT, ha => by
    rcases fragTy_cases (hasV_fragTy ha) with
      rfl | rfl | rfl | ⟨sg, w, _, rfl⟩ | rfl | ⟨d, hd, rfl⟩ | ⟨A, hA, rfl⟩ | ⟨A, B, _, _, _, rfl⟩ |
        ⟨As, B, rfl⟩ | ⟨Ts, rfl⟩
    · obtain ⟨i, rfl⟩ := hasV_int ha; rfl
    · obtain ⟨i, rfl⟩ := hasV_bool ha; rfl
    · obtain ⟨p, rfl⟩ := hasV_real ha; rfl
    · obtain ⟨x, rfl, _⟩ := hasV_bv ha; rfl
    · cases a <;> try no_hasV ha
      rfl
    · obtain ⟨c, xs, d1, i, fs, rfl, hc, hs, hxs⟩ := hasV_data ha
      simp only [noFin]
      refine noFins_iff.mpr fun x hx => ?_
      obtain ⟨U, hU, hxU⟩ := forall₂_mem_left hxs hx
      refine noFin_hasV_k hD k x U (by
        have h1 := List.sizeOf_lt_of_mem hx
        simp only [Value.ADTV.sizeOf_spec] at hka
        omega) ?_ hxU
      obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hU
      have hdt : dt = true := by simpa only [finFree] using hT
      have hdm := (findCtor_spec hc).1
      have hcm := List.mem_of_getElem? (findCtor_spec hc).2
      have hD' := hD hdt
      simp only [dataFinFree, List.all_eq_true] at hD'
      rw [hdt]
      exact hD' d1 hdm (c, fs) hcm f hf
    · obtain ⟨Ba, xs, rfl, -, -, hxs⟩ := hasV_set ha
      simp only [noFin]
      refine noFins_iff.mpr fun x hx => noFin_hasV_k hD k x A (by
        have h1 := List.sizeOf_lt_of_mem hx
        simp only [Value.SetV.sizeOf_spec] at hka
        omega) (by simpa only [finFree] using hT) (hxs x hx)
    · obtain ⟨A1, B1, xs, d, rfl, hA1, -, -, -, -, hd, hes⟩ := hasV_map ha
      simp only [finFree, Bool.and_eq_true, Bool.not_eq_true'] at hT
      obtain ⟨⟨hk, hTA⟩, hTB⟩ := hT
      simp only [Value.MapV.sizeOf_spec] at hka
      simp only [noFin, hA1, hk, Bool.not_false, Bool.true_and, Bool.and_eq_true]
      refine ⟨noFinE_iff.mpr fun e he => ?_, noFin_hasV_k hD k d B (by omega) hTB hd⟩
      have h1 := List.sizeOf_lt_of_mem he
      obtain ⟨a, b⟩ := e
      simp only [MapEntry.MapEntry.sizeOf_spec] at h1
      exact ⟨noFin_hasV_k hD k a A (by omega) hTA (hes _ he).1,
        noFin_hasV_k hD k b B (by omega) hTB (hes _ he).2⟩
    · cases a <;> try no_hasV ha
      rfl
    · obtain ⟨xs, rfl, hxs⟩ := hasV_tuple ha
      simp only [noFin]
      refine noFins_iff.mpr fun x hx => ?_
      obtain ⟨U, hU, hxU⟩ := forall₂_mem_left hxs hx
      exact noFin_hasV_k hD k x U (by
        have h1 := List.sizeOf_lt_of_mem hx
        simp only [Value.TupleV.sizeOf_spec] at hka
        omega) (finFrees_iff.mp (by simpa only [finFree] using hT) U hU) hxU

/-- The values of a type of `finFreeD` hold no map over Booleans or bit-vectors. -/
theorem noFin_hasV {D : List Data} {a : Value} {T : Ty} (hT : finFreeD D T = true)
    (ha : HasV D a T) : noFin a = true :=
  noFin_hasV_k (dt := dataFinFree D) id _ a T (Nat.lt_succ_self _) hT ha

/-- The keys of a map of the bridge hold no map over Booleans or bit-vectors. -/
theorem noFin_keys {D : List Data} {A B A' B' : Ty} {es : List MapEntry} {d : Value}
    (h : HasV D (.MapV A' B' es d) (.MapType A B)) : ∀ e ∈ es, noFin (entKey e) = true := by
  obtain ⟨_, _, _, _, he, -, -, -, -, -, -, hes⟩ := hasV_map h
  cases he
  exact fun e hm => noFin_hasV (hasV_map_finFree h) (hes e hm).1

/-- The values of a type that the semantics compares are first-order. -/
theorem foV_hasV {D : List Data} {a : Value} {T : Ty} (hE : EqTy D T) (ha : HasV D a T) : FoV a :=
  foV_hasV_k _ a T (Nat.lt_succ_self _) hE ha

/-- Values of a type that the semantics compares are the same value of Logos exactly when they have
the same normal form for the equality of the semantics (`canonK`). -/
theorem trV_canonK_eq {D : List Data} (hD : DataOk D) {v v' : Value} {T : Ty} (hE : EqTy D T)
    (h1 : HasV D v T) (h2 : HasV D v' T) : trV D v = trV D v' ↔ canonK v = canonK v' :=
  trV_canonK hD h1 h2 (foV_hasV hE h1) (foV_hasV hE h2)

/-- Values of a type that the semantics compares, without maps over Booleans or bit-vectors, are the
same value of Logos exactly when they have the same normal form `canonD`. -/
theorem trV_canonD_eq {D : List Data} (hD : DataOk D) {v v' : Value} {T : Ty} (hE : EqTy D T)
    (h1 : HasV D v T) (h2 : HasV D v' T) (n1 : noFin v = true) (n2 : noFin v' = true) :
    trV D v = trV D v' ↔ canonD v = canonD v' :=
  trV_canonD hD h1 h2 (foV_hasV hE h1) (foV_hasV hE h2) n1 n2

theorem keyCls_congr {nf nf' : Value → Value} {v : Value} {es : List MapEntry}
    (h : ∀ e ∈ es, nf (entryKey e) = nf' (entryKey e)) : keyCls v es nf = keyCls v es nf' := by
  simp only [keyCls]
  exact List.filter_congr fun e he => by rw [h e he]

/-- Values of a type of the bridge with the same normal form `canonD` have the same normal form
`canonK`: the keys of their maps hold no map over Booleans or bit-vectors (`finFreeD`), so the two
normal forms class them alike. -/
theorem canonK_of_canonD {D : List Data} {v v' : Value} {T : Ty} (h1 : HasV D v T)
    (h2 : HasV D v' T) (h : canonD v = canonD v') : canonK v = canonK v' := by
  suffices H : ∀ s v v' T, sizeOf v < s → sizeOf v' < s → HasV D v T → HasV D v' T →
      canonD v = canonD v' → canonK v = canonK v' from
    H _ v v' T (Nat.lt_succ_of_le (Nat.le_max_left _ _))
      (Nat.lt_succ_of_le (Nat.le_max_right _ _)) h1 h2 h
  clear h1 h2 h
  intro s
  induction s with
  | zero => intro _ _ _ h; omega
  | succ s ih =>
  have hl : ∀ (vs vs' : List Value) (Ts : List Ty), (∀ x ∈ vs, sizeOf x < s) →
      (∀ x ∈ vs', sizeOf x < s) → HasVs D vs Ts → HasVs D vs' Ts →
      canonDs vs = canonDs vs' → canonKs vs = canonKs vs' := by
    intro vs
    induction vs with
    | nil =>
      intro vs' Ts _ _ h1 h2 _
      cases Ts <;> cases vs' <;> simp_all [HasVs, canonKs]
    | cons v vs ihv =>
      intro vs' Ts hs hs' h1 h2 he
      cases Ts with
      | nil => simp [HasVs] at h1
      | cons T Ts =>
      cases vs' with
      | nil => simp [HasVs] at h2
      | cons v' vs' =>
      simp only [HasVs] at h1 h2
      simp only [canonDs, List.cons.injEq] at he
      simp only [canonKs, List.cons.injEq]
      exact ⟨ih v v' T (hs v (.head _)) (hs' v' (.head _)) h1.1 h2.1 he.1,
        ihv vs' Ts (fun x hx => hs x (.tail _ hx)) (fun x hx => hs' x (.tail _ hx)) h1.2 h2.2 he.2⟩
  intro v v' T hs hs' h1 h2 he
  cases T with
  | MapType A B =>
    obtain ⟨A1, B1, xs, d, rfl, hA1, -, hA, -, hk, hd, hxs⟩ := hasV_map h1
    obtain ⟨A2, B2, ys, e, rfl, hA2, -, -, -, -, he', hys⟩ := hasV_map h2
    have nx := noFin_keys h1
    have ny := noFin_keys h2
    have cx : ∀ v, keyCls v xs canonK = keyCls v xs canonD := fun v =>
      keyCls_congr fun z hz => canonK_eq_canonD (nx z hz)
    have cy : ∀ v, keyCls v ys canonK = keyCls v ys canonD := fun v =>
      keyCls_congr fun z hz => canonK_eq_canonD (ny z hz)
    obtain ⟨hde, hcl⟩ := canonD_map_cls.mp he
    have hlk : ∀ v, canonK (clsVal d (keyCls v xs canonK)) = canonK (clsVal e (keyCls v ys canonK)) := by
      intro v
      obtain ⟨gx, sx⟩ : HasV D (clsVal d (keyCls v xs)) B ∧
          sizeOf (clsVal d (keyCls v xs)) < sizeOf (Value.MapV A1 B1 xs d) := by
        simp only [clsVal]
        cases hc : (keyCls v xs).head? with
        | none => exact ⟨hd, by simp only [Option.elim, Value.MapV.sizeOf_spec]; omega⟩
        | some z =>
          have hz := (mem_keyCls.mp (List.mem_of_mem_head? hc)).1
          have := sizeOf_entries hz
          obtain ⟨zk, zv⟩ := z
          exact ⟨(hxs _ hz).2, by simp only [entryVal, entVal, Value.MapV.sizeOf_spec, Option.elim] at this ⊢; omega⟩
      obtain ⟨gy, sy⟩ : HasV D (clsVal e (keyCls v ys)) B ∧
          sizeOf (clsVal e (keyCls v ys)) < sizeOf (Value.MapV A2 B2 ys e) := by
        simp only [clsVal]
        cases hc : (keyCls v ys).head? with
        | none => exact ⟨he', by simp only [Option.elim, Value.MapV.sizeOf_spec]; omega⟩
        | some z =>
          have hz := (mem_keyCls.mp (List.mem_of_mem_head? hc)).1
          have := sizeOf_entries hz
          obtain ⟨zk, zv⟩ := z
          exact ⟨(hys _ hz).2, by simp only [entryVal, entVal, Value.MapV.sizeOf_spec, Option.elim] at this ⊢; omega⟩
      rw [cx, cy]
      exact ih _ _ B (by omega) (by omega) gx gy (hcl v)
    by_cases hT : finTag A = true
    · rw [canonK_map_fin (by rw [hA1]; exact hT) (hA2.trans hA1.symm)]
      intro κ _
      rw [lookupC_clsK, lookupC_clsK]
      exact hlk κ
    · have hT' : finTag A = false := by simpa using hT
      rw [canonK_map_cls (by rw [hA1]; exact hT') (by rw [hA2]; exact hT')]
      exact ⟨ih d e B (by simp only [Value.MapV.sizeOf_spec] at hs; omega)
        (by simp only [Value.MapV.sizeOf_spec] at hs'; omega) hd he' hde, hlk⟩
  | SetType E =>
    cases v <;> simp only [HasV] at h1
    cases v' <;> simp only [HasV] at h2
    rename_i B xs B' ys
    obtain ⟨-, -, hx⟩ := h1
    obtain ⟨-, -, hy⟩ := h2
    replace hx := hasVall_iff.mp hx
    replace hy := hasVall_iff.mp hy
    simp only [Value.SetV.sizeOf_spec] at hs hs'
    obtain ⟨e1, e2⟩ := canonD_set_eq.mp he
    refine canonK_set_eq.mpr ⟨fun x hxm => ?_, fun y hym => ?_⟩
    · obtain ⟨y, hym, ey⟩ := e1 x hxm
      exact ⟨y, hym, ih y x E (by have := List.sizeOf_lt_of_mem hym; omega)
        (by have := List.sizeOf_lt_of_mem hxm; omega) (hy y hym) (hx x hxm) ey⟩
    · obtain ⟨x, hxm, ex⟩ := e2 y hym
      exact ⟨x, hxm, ih x y E (by have := List.sizeOf_lt_of_mem hxm; omega)
        (by have := List.sizeOf_lt_of_mem hym; omega) (hx x hxm) (hy y hym) ex⟩
  | ADTType s args =>
    cases args with
    | cons _ _ => cases v <;> simp [HasV] at h1
    | nil =>
    cases v <;> simp only [HasV] at h1
    cases v' <;> simp only [HasV] at h2
    rename_i c tps vs c' tps' vs'
    obtain ⟨rfl, d, i, fs, hc, hd, hvs⟩ := h1
    obtain ⟨rfl, d', i', fs', hc', hd', hvs'⟩ := h2
    simp only [canonD, Value.ADTV.injEq, true_and] at he
    obtain ⟨rfl, he⟩ := he
    rw [hc] at hc'
    cases hc'
    simp only [Value.ADTV.sizeOf_spec] at hs hs'
    simp only [canonK, Value.ADTV.injEq, true_and]
    exact hl vs vs' _ (fun x hx => by have := List.sizeOf_lt_of_mem hx; omega)
      (fun x hx => by have := List.sizeOf_lt_of_mem hx; omega) hvs hvs' he
  | TupleType Ts =>
    cases v <;> simp only [HasV] at h1
    cases v' <;> simp only [HasV] at h2
    rename_i vs vs'
    simp only [Value.TupleV.sizeOf_spec] at hs hs'
    simp only [canonD, Value.TupleV.injEq] at he
    simp only [canonK, Value.TupleV.injEq]
    exact hl vs vs' _ (fun x hx => by have := List.sizeOf_lt_of_mem hx; omega)
      (fun x hx => by have := List.sizeOf_lt_of_mem hx; omega) h1.2 h2.2 he
  | _ =>
    cases v <;> cases v' <;> first | (simp only [HasV] at h1; done) | (simp only [HasV] at h2; done) |
      (simp only [canonD] at he; simp only [canonK, he])

/-- Values of a type of the bridge with the same normal form `canonD` are the same SMT value. -/
theorem trV_eq_of_canonD {D : List Data} (hD : DataOk D) {v v' : Value} {T : Ty} (h1 : HasV D v T)
    (h2 : HasV D v' T) (f1 : FoV v) (f2 : FoV v') (h : canonD v = canonD v') : trV D v = trV D v' :=
  (trV_canonK hD h1 h2 f1 f2).mpr (canonK_of_canonD h1 h2 h)

/-- Values of a type that the semantics compares, with the same normal form `canonD`, are the same
SMT value. -/
theorem trV_eq_of_canonD_eq {D : List Data} (hD : DataOk D) {v v' : Value} {T : Ty} (hE : EqTy D T)
    (h1 : HasV D v T) (h2 : HasV D v' T) (h : canonD v = canonD v') : trV D v = trV D v' :=
  trV_eq_of_canonD hD h1 h2 (foV_hasV hE h1) (foV_hasV hE h2) h

/-- The value of a key of the entries of a map of Logos is that of the first entry of its class for
`canonK`. -/
theorem getE_clsK_eq {D : List Data} (hD : DataOk D) {A : Ty} (hE : EqTy D A) {es : List MapEntry}
    {d k : Value} (hes : ∀ e ∈ es, HasV D (entKey e) A) (hk : HasV D k A) :
    getE D d k es = clsVal d (keyCls (canonK k) es canonK) :=
  getE_clsK fun e he => trV_canonK_eq hD hE (hes e he) hk

/-- The value of a key of the entries of a map of Logos, of keys without maps over Booleans or
bit-vectors, is that of its first entry of its normal form. -/
theorem getE_mget {D : List Data} (hD : DataOk D) {A : Ty} (hE : EqTy D A) {es : List MapEntry}
    {d k : Value} (hes : ∀ e ∈ es, HasV D (entKey e) A) (hk : HasV D k A)
    (nes : ∀ e ∈ es, noFin (entKey e) = true) (nk : noFin k = true) :
    getE D d k es = mget es d k :=
  getE_cls fun e he => trV_canonD_eq hD hE (hes e he) hk (nes e he) nk

end Inox.Joined
