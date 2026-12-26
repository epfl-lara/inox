/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Data
public import Inox.Lowered.CanonK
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

/-- First-order values of a type of the query are the same value of Logos exactly when they have
the same normal form. -/
theorem trV_canonD {D : List Data} (hD : DataOk D) {v v' : Value} {T : Ty} (h1 : HasV D v T)
    (h2 : HasV D v' T) (f1 : FoV v) (f2 : FoV v') : trV D v = trV D v' ↔ canonD v = canonD v' := by
  suffices h : ∀ s v v' T, sizeOf v < s → sizeOf v' < s → HasV D v T → HasV D v' T → FoV v → FoV v' →
      (trV D v = trV D v' ↔ canonD v = canonD v') from
    h _ v v' T (Nat.lt_succ_of_le (Nat.le_max_left _ _))
      (Nat.lt_succ_of_le (Nat.le_max_right _ _)) h1 h2 f1 f2
  clear h1 h2 f1 f2
  intro s
  induction s with
  | zero => intro _ _ _ h; omega
  | succ s ih =>
  have hl : ∀ (vs vs' : List Value) (Ts : List Ty), (∀ x ∈ vs, sizeOf x < s) →
      (∀ x ∈ vs', sizeOf x < s) → HasVs D vs Ts → HasVs D vs' Ts → (∀ x ∈ vs, FoV x) → (∀ x ∈ vs', FoV x) →
      (vs.map (trV D) = vs'.map (trV D) ↔ canonDs vs = canonDs vs') := by
    intro vs
    induction vs with
    | nil =>
      intro vs' Ts _ _ h1 h2 _ _
      cases Ts <;> cases vs' <;> simp_all [HasVs, canonDs]
    | cons v vs ihv =>
      intro vs' Ts hs hs' h1 h2 f1 f2
      cases Ts with
      | nil => simp [HasVs] at h1
      | cons T Ts =>
      cases vs' with
      | nil => simp [HasVs] at h2
      | cons v' vs' =>
      simp only [HasVs] at h1 h2
      simp only [List.map_cons, List.cons.injEq, canonDs]
      exact and_congr (ih v v' T (hs v (.head _)) (hs' v' (.head _)) h1.1 h2.1 (f1 v (.head _)) (f2 v' (.head _)))
        (ihv vs' Ts (fun x hx => hs x (.tail _ hx)) (fun x hx => hs' x (.tail _ hx)) h1.2 h2.2 (fun x hx => f1 x (.tail _ hx))
          fun x hx => f2 x (.tail _ hx))
  intro v v' T hs hs' h1 h2 f1 f2
  cases T with
  | IntegerType =>
    cases v <;> simp only [HasV] at h1
    cases v' <;> simp only [HasV] at h2
    simp [trV, canonD]
  | BooleanType =>
    cases v <;> simp only [HasV] at h1
    cases v' <;> simp only [HasV] at h2
    simp [trV, canonD]
  | RealType =>
    cases v <;> simp only [HasV] at h1
    cases v' <;> simp only [HasV] at h2
    obtain ⟨q, rfl, rfl⟩ := h1
    obtain ⟨q', rfl, rfl⟩ := h2
    simp only [trV, ratOf_num_den, canonD, Value.RealV.injEq]
    constructor
    · intro h
      have hq : q = q' := by simpa [SmtEval.native_rat_to_real] using h
      simp [hq]
    · rintro ⟨hn, hd⟩
      rw [show q = q' from Rat.ext hn (by exact_mod_cast hd)]
  | StringType =>
    cases v <;> simp only [HasV] at h1
    cases v' <;> simp only [HasV] at h2
    simp only [canonD, Value.StringV.injEq]
    refine ⟨fun h => ?_, fun h => by rw [h]⟩
    simp only [trV, Smtm.SmtValue.Seq.injEq] at h
    exact pack_string_inj (fun c hc => (h1 c hc).1) (fun c hc => (h2 c hc).1) h
  | BVType sg w =>
    cases v <;> simp only [HasV] at h1
    cases v' <;> simp only [HasV] at h2
    obtain ⟨rfl, rfl, -⟩ := h1
    obtain ⟨rfl, rfl, -⟩ := h2
    simp [trV, canonD]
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
    simp only [canonD, Value.ADTV.injEq, true_and]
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
    simpa only [canonD, Value.TupleV.injEq] using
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
    have hi : ∀ x ∈ xs, ∀ y ∈ ys, (trV D x = trV D y ↔ canonD x = canonD y) := fun x hxm y hym =>
      ih x y E (by have := List.sizeOf_lt_of_mem hxm; omega)
        (by have := List.sizeOf_lt_of_mem hym; omega) (hx x hxm) (hy y hym)
        (foV_set f1 x hxm) (foV_set f2 y hym)
    rw [trV_retag xs hB hA, trV_retag ys hB' hA, trV_set_eq hD hA hx hy, canonD_set_eq]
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
    -- the keys of both maps are values of the type of the keys, smaller than the maps
    have hks : ∀ z ∈ xs ++ ys, HasV D (entKey z) A ∧ FoV (entKey z) ∧ sizeOf (entKey z) < s := by
      intro z hz
      rcases List.mem_append.mp hz with hz | hz
      · exact ⟨(hxs z hz).1, fK fx z hz, szK hs z hz⟩
      · exact ⟨(hys z hz).1, fK fy z hz, szK hs' z hz⟩
    have hkk : ∀ z ∈ xs ++ ys, ∀ z' ∈ xs ++ ys,
        (trV D (entKey z) = trV D (entKey z') ↔ canonD (entKey z) = canonD (entKey z')) :=
      fun z hz z' hz' => ih _ _ A (hks z hz).2.2 (hks z' hz').2.2 (hks z hz).1 (hks z' hz').1
        (hks z hz).2.1 (hks z' hz').2.1
    -- so do their lookups of these keys
    have hlk : ∀ z ∈ xs ++ ys,
        (trV D (getE D d (entKey z) xs) = trV D (getE D e (entKey z) ys) ↔
          canonD (clsVal d (keyCls (canonD (entKey z)) xs)) =
            canonD (clsVal e (keyCls (canonD (entKey z)) ys))) := by
      intro z hz
      obtain ⟨gx, sx⟩ := getE_props (k := entKey z) hd hxs A1 B1
      obtain ⟨gy, sy⟩ := getE_props (k := entKey z) he hys A2 B2
      have ex := getE_cls (d := d) fun x hx => hkk x (List.mem_append_left _ hx) z hz
      have ey := getE_cls (d := e) fun y hy => hkk y (List.mem_append_right _ hy) z hz
      rw [ex] at gx sx ⊢
      rw [ey] at gy sy ⊢
      exact ih _ _ B (by omega) (by omega) gx gy (foV_clsVal fd fx) (foV_clsVal fe fy)
    have hde := ih d e B (by simp only [Value.MapV.sizeOf_spec] at hs; omega)
      (by simp only [Value.MapV.sizeOf_spec] at hs'; omega) hd he fd fe
    rw [trV_map_retag (B := B) xs d hA1 hA, trV_map_retag (B := B) ys e hA2 hA,
      trV_map_eq hD hA hk hd he hxs hys, canonD_map_cls, hde]
    refine and_congr_right fun hd0 => ⟨fun h v => ?_, fun h z hz => (hlk z hz).mpr (h _)⟩
    by_cases hv : ∃ z ∈ xs ++ ys, canonD (entKey z) = v
    · obtain ⟨z, hz, rfl⟩ := hv
      exact (hlk z hz).mp (h z hz)
    · rw [keyCls_nil fun a b hm e => hv ⟨_, List.mem_append_left _ hm, e⟩,
        keyCls_nil fun a b hm e => hv ⟨_, List.mem_append_right _ hm, e⟩]
      exact hd0
  | FunctionType As B =>
    cases v <;> simp only [HasV] at h1
    cases f1 with | prim h => simp [IsPrim] at h
  | _ => cases v <;> simp [HasV] at h1

/-- The keys and the values of a map of Logos are of types that the semantics compares. -/
theorem hasV_eqTys {D : List Data} {A B A' B' : Ty} {es : List MapEntry} {d : Value}
    (h : HasV D (.MapV A' B' es d) (.MapType A B)) : EqTy D A ∧ EqTy D B := by
  simp only [HasV] at h
  exact h.2.2.2.2.1.2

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

/-- The values of a type that the semantics compares are first-order. -/
theorem foV_hasV {D : List Data} {a : Value} {T : Ty} (hE : EqTy D T) (ha : HasV D a T) : FoV a :=
  foV_hasV_k _ a T (Nat.lt_succ_self _) hE ha

/-- Values of a type that the semantics compares are the same value of Logos exactly when they have
the same normal form. -/
theorem trV_canonD_eq {D : List Data} (hD : DataOk D) {v v' : Value} {T : Ty} (hE : EqTy D T)
    (h1 : HasV D v T) (h2 : HasV D v' T) : trV D v = trV D v' ↔ canonD v = canonD v' :=
  trV_canonD hD h1 h2 (foV_hasV hE h1) (foV_hasV hE h2)

/-- The value of a key of the entries of a map of Logos is that of its first entry of its normal
form. -/
theorem getE_mget {D : List Data} (hD : DataOk D) {A : Ty} (hE : EqTy D A) {es : List MapEntry}
    {d k : Value} (hes : ∀ e ∈ es, HasV D (entKey e) A) (hk : HasV D k A) :
    getE D d k es = mget es d k :=
  getE_cls fun e he => trV_canonD_eq hD hE (hes e he) hk

end Inox.Joined
