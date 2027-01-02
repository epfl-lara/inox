/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.Up
public import Inox.Bridge.Binders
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
# Sets and maps of primitive values as witnesses

The counterexample of a quantifier over sets or maps of primitive values, which may be refined, is a
set or a map of the query of the types without their refinements (`collWit`): the value of the
semantics is of primitive elements, or keys and values, of these types (`CollV`), which the lowering
keeps.
-/

namespace Inox.Joined

open Inox.Semantics Inox.Bridge Inox.Lowered
open Inox.Encoded (IsPrim)

set_option linter.unusedSectionVars false

variable [FunTyping] [FunCodes]

/-- The kind of the values of a primitive type of elements of a set or a map of the query, other
than the reals. -/
def collPrim : Ty → Option PK
  | .IntegerType => some .int
  | .BooleanType => some .bool
  | .StringType => some .str
  | .BVType false w => if 0 < w then some (.bv false w) else none
  | _ => none

/-- `collPrim` of a type of keys of a map of the query, which has infinitely many values. -/
def collKey : Ty → Option PK
  | .IntegerType => some .int
  | .StringType => some .str
  | _ => none

theorem collPrim_spec {E : Ty} {p : PK} (h : collPrim E = some p) :
    QPrimTy E ∧ p.ty = E ∧ plainQField [] E = true := by
  unfold collPrim at h
  split at h
  · cases h; exact ⟨.inl rfl, rfl, rfl⟩
  · cases h; exact ⟨.inr (.inl rfl), rfl, rfl⟩
  · cases h; exact ⟨.inr (.inr (.inr rfl)), rfl, rfl⟩
  · split at h <;> cases h
    next hw => exact ⟨.inr (.inr (.inl ⟨_, _, rfl⟩)), rfl, by simpa [plainQField] using hw⟩
  · cases h

/-- The types of `collPrim` are types of the bridge. -/
theorem collPrim_frag {D : List Data} {E : Ty} {p : PK} (h : collPrim E = some p) :
    FragTy D E ∧ EqTy D E ∧ fieldTyN [] E = true := by
  unfold collPrim at h
  split at h
  · exact ⟨trivial, ⟨trivial, .inl trivial⟩, rfl⟩
  · exact ⟨trivial, ⟨trivial, .inl trivial⟩, rfl⟩
  · exact ⟨trivial, ⟨trivial, .inl trivial⟩, rfl⟩
  · split at h <;> cases h
    next hw => exact ⟨by simpa [FragTy] using hw, ⟨trivial, .inl trivial⟩, by simp [fieldTyN, hw]⟩
  · cases h

/-- The values of a type of `collPrim` are of its kind. -/
theorem collPrim_has {D : List Data} {T : Id → List Ty → Option (Id × List LK)}
    {Cd : Vals} {E : Ty} {p : PK} (h : collPrim E = some p) {v : Value}
    (hv : HasV D v E) : Has T Cd p.lk v ∧ p.ofV v := by
  unfold collPrim at h
  split at h
  · cases h; cases v <;> simp only [HasV] at hv
    exact ⟨.int _, _, rfl⟩
  · cases h; cases v <;> simp only [HasV] at hv
    exact ⟨.bool _, _, rfl⟩
  · cases h; cases v <;> simp only [HasV] at hv
    exact ⟨.str hv, _, rfl, hv⟩
  · split at h <;> cases h
    cases v <;> simp only [HasV] at hv
    obtain ⟨rfl, rfl, h1⟩ := hv
    exact ⟨.bv h1, _, rfl, h1⟩
  · cases h

/-- Values of a type of `collPrim` are those of the bridge, in any program. -/
theorem collPrim_hasV {O : Oracle} (hO : O.Sound) {D : List Data} {P : Program}
    {E : Ty} {p : PK} (h : collPrim E = some p) {env : Env} {v : Value}
    (hv : O.has_type P env v E = true) : HasV D v E := by
  unfold collPrim at h
  split at h
  · rw [hO.has_type _ _ _ _ (by wf_leaf)] at hv; cases v <;> simp_all [HasV]
  · rw [hO.has_type _ _ _ _ (by wf_leaf)] at hv; cases v <;> simp_all [HasV]
  · exact (str_has_type_iff hO).mp hv
  · rw [hO.has_type _ _ _ _ (by wf_leaf)] at hv
    split at h <;> cases h
    next hw =>
      cases v <;> simp_all [HasV]
      rw [← pow2_eq hw.le, ← hv.1.2]; exact hv.2.2
  · cases h

theorem PK.lk_primLike (p : PK) : p.lk.primLike = true := by cases p <;> rfl

/-- The lowerings at a primitive kind are the values of the kind themselves. -/
theorem vk_pk {K : CMap} {C : Codes} {CT : DCodes} {p : PK} {v v' : Value} :
    VK K C p.lk v v' CT ↔ p.ofV v ∧ v' = v := by
  cases p <;> simp only [PK.lk, VK, PK.ofV]

theorem isPrim_ofV {p : PK} {v : Value} (h : p.ofV v) : IsPrim v = true := by
  cases p with
  | real => obtain ⟨_, _, rfl, -⟩ := h; rfl
  | bv | str => obtain ⟨_, rfl, -⟩ := h; rfl
  | _ => obtain ⟨_, rfl⟩ := h; rfl

/-- Distinct values are distinct as the lowering checks sets and keys. -/
theorem prims_distinct_of_nodup {xs : List Value} (h : xs.Nodup) : prims_distinct xs = true :=
  (Inox.prims_distinct_iff xs).mpr
    ((List.nodup_iff_pairwise_ne.mp h).imp fun {a b} (hab : a ≠ b) (_ : eq_prim a = true) => hab)

section
open Classical
variable {O : Oracle} {P : Program} {fuel : Int}

/-- The equality of the semantics compares primitive values of one kind as values. -/
theorem value_eq_pk (hO : O.Sound) {p : PK} {a b : Value} (ha : p.ofV a) (hb : p.ofV b) :
    O.value_eq P fuel a b = .Ok (decide (a = b)) := by
  rw [hO.value_eq]
  cases p with
  | real => obtain ⟨_, _, rfl, -⟩ := ha; obtain ⟨_, _, rfl, -⟩ := hb; rfl
  | bv | str => obtain ⟨_, rfl, -⟩ := ha; obtain ⟨_, rfl, -⟩ := hb; rfl
  | _ => obtain ⟨_, rfl⟩ := ha; obtain ⟨_, rfl⟩ := hb; rfl

theorem pk_noClo {p : PK} {v : Value} (h : p.ofV v) : contains_function v = false := by
  cases p with
  | real => obtain ⟨_, _, rfl, -⟩ := h; rfl
  | bv | str => obtain ⟨_, rfl, -⟩ := h; rfl
  | _ => obtain ⟨_, rfl⟩ := h; rfl

/-- The semantics finds primitive values of one kind distinct exactly where they are. -/
theorem distinct_values_pk (hO : O.Sound) {p : PK} {xs : List Value} (hx : ∀ x ∈ xs, p.ofV x) :
    distinct_values O P fuel xs = .Ok (decide xs.Nodup) := by
  rw [distinct_of_eq hO (κ := id) (fun a ha => pk_noClo (hx a ha))
    fun a ha b hb => value_eq_pk hO (hx a ha) (hx b hb), List.map_id]

theorem nodup_of_distinct_pk (hO : O.Sound) {p : PK} {xs : List Value} (hx : ∀ x ∈ xs, p.ofV x)
    (h : distinct_values O P fuel xs = .Ok true) : xs.Nodup := by
  simpa [distinct_values_pk hO hx] using h
end

/-- The values of a type of `collPrim` don't depend on the datatypes of the query. -/
theorem collPrim_any {D D' : List Data} {E : Ty} {p : PK} (h : collPrim E = some p) {v : Value}
    (hv : HasV D v E) : HasV D' v E := by
  unfold collPrim at h
  split at h
  · cases v <;> simp_all [HasV]
  · cases v <;> simp_all [HasV]
  · cases v <;> simp_all [HasV]
  · cases v <;> simp_all [HasV]
  · cases h

/-- `collPrim_hasV`, conversely. -/
theorem collPrim_has_type {O : Oracle} (hO : O.Sound) {D : List Data} {P : Program}
    {E : Ty} {p : PK} (h : collPrim E = some p) {env : Env} {v : Value}
    (hv : HasV D v E) : O.has_type P env v E = true := by
  unfold collPrim at h
  split at h
  · rw [hO.has_type _ _ _ _ (by wf_leaf)]; cases v <;> simp_all [HasV]
  · rw [hO.has_type _ _ _ _ (by wf_leaf)]; cases v <;> simp_all [HasV]
  · exact (str_has_type_iff hO).mpr hv
  · rw [hO.has_type _ _ _ _ (by wf_leaf)]
    split at h <;> cases h
    next hw =>
      cases v <;> simp only [HasV] at hv
      obtain ⟨rfl, rfl, h0, h1, h2⟩ := hv
      simp [h1, pow2_eq hw.le, h2]
  · cases h

/-- The type `E` of `collPrim` is its own erasure, whatever types the type parameters have. -/
theorem collPrim_resolve {O : Oracle} (hO : O.Sound) {tenv : List TypeBinding} {p : PK} :
    ∀ {T : Ty}, collPrim (baseTy T) = some p → erase (O.resolve tenv T) = baseTy T
  | .RefinementType x U q, h => by
    rw [hO.resolve]
    simp only [erase, baseTy] at h ⊢
    exact collPrim_resolve hO h
  | .IntegerType, h | .BooleanType, h | .StringType, h | .BVType _ _, h => by
    simp only [baseTy] at h ⊢
    rw [resolve_frag (D := []) hO tenv _ (collPrim_frag h).1]
    exact erase_frag (D := []) (collPrim_frag h).1
  | .TupleType _, h | .FunctionType _ _, h | .PiType _ _, h | .SigmaType _ _, h | .UnitType, h
  | .CharType, h | .RealType, h | .FPType _ _, h | .RoundingModeType, h | .TypeParameter _, h
  | .SetType _, h | .BagType _, h | .MapType _ _, h | .ADTType _ _, h | .PropType, h => by
    simp [baseTy, collPrim] at h

open Classical in
/-- Distinct primitive values of one kind are those that the semantics finds distinct. -/
theorem distinct_of_nodup_pk {O : Oracle} (hO : O.Sound) {P : Program} {fuel : Int} {p : PK}
    {xs : List Value} (hx : ∀ x ∈ xs, p.ofV x) (h : xs.Nodup) :
    distinct_values O P fuel xs = .Ok true := by
  rw [distinct_values_pk hO hx, decide_eq_true h]

/-- The type of the variable of the query that witnesses a parameter of a type of sets or maps of
primitive values, which is the type without the refinements of these values, and its kind. -/
def collWit : Ty → Option (Ty × LK)
  | .SetType A => (collPrim (baseTy A)).map fun p => (.SetType (baseTy A), .mset (some (baseTy A)) p.lk)
  | .MapType A B => match collKey (baseTy A), collPrim (baseTy B) with
    | some p, some q => some (.MapType (baseTy A) (baseTy B),
        .mmap (some (baseTy A)) (some (baseTy B)) p.lk q.lk)
    | _, _ => none
  | _ => none

/-- The value is a set or a map of the type `T` of the query, of distinct primitive elements, or
keys, of the kind `k`. -/
def CollV : Value → Ty → LK → Prop
  | .SetV A xs, .SetType E, k =>
    ∃ p, k = .mset (some E) p.lk ∧ collPrim E = some p ∧ erase A = E ∧ (∀ x ∈ xs, HasV [] x E) ∧ xs.Nodup
  | .MapV A B es d, .MapType E F, k =>
    ∃ p q, k = .mmap (some E) (some F) p.lk q.lk ∧ collKey E = some p ∧ collPrim F = some q ∧ erase A = E ∧ erase B = F ∧ HasV [] d F ∧
      (∀ e ∈ es, HasV [] (entKey e) E ∧ HasV [] (entVal e) F) ∧ (map_keys es).Nodup
  | _, _, _ => False

theorem collKey_prim {E : Ty} {p : PK} (h : collKey E = some p) : collPrim E = some p := by
  unfold collKey at h
  split at h <;> cases h <;> rfl

/-- The keys of a type of `collKey` hold no map. -/
theorem collKey_finFree {D : List Data} {E : Ty} {p : PK} (h : collKey E = some p) :
    finFreeD D E = true := by
  unfold collKey at h
  split at h <;> first | rfl | cases h

theorem collKey_inf {D : List Data} {E : Ty} {p : PK} (h : collKey E = some p) : KeyInf D E := by
  unfold collKey at h
  split at h
  · simp [KeyInf, trT, infSort]
  · simp [KeyInf, trT, infSort]
  · cases h

theorem entKeys_hasV {D : List Data} {E F : Ty} {es : List MapEntry}
    (h : ∀ e ∈ es, HasV D (entKey e) E ∧ HasV D (entVal e) F) :
    ∀ k ∈ map_keys es, HasV D k E := by
  intro k hk
  rw [Inox.Bridge.map_keys_eq] at hk
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hk
  exact (h e he).1

/-- A value of a type of `collWit` is one of its witness. -/
theorem collWit_v {O : Oracle} (hO : O.Sound) {P : Program} (hTW : O.Answered) {E : Env}
    {T T' : Ty} {k : LK} (h : collWit T = some (T', k)) {v : Value}
    (hv : O.has_type P E v T = true) : CollV v T' k := by
  unfold collWit at h
  split at h
  · next A =>
    obtain ⟨p, hA, he⟩ := Option.map_eq_some_iff.mp h
    cases he
    obtain ⟨B, xs, rfl, hB, hx, f, hd⟩ := (has_type_set hO hTW).mp hv
    have hxs : ∀ x ∈ xs, HasV [] x (baseTy A) := fun x hm =>
      collPrim_hasV hO hA (has_type_base hO hTW _ (hx x hm))
    exact ⟨p, rfl, hA, hB.trans (collPrim_resolve hO hA), hxs, nodup_of_distinct_pk hO
      (fun x hm => (collPrim_has (T := fun _ _ => none) (Cd := { code := fun _ _ => False }) hA (hxs x hm)).2) hd⟩
  · next A B =>
    split at h
    · next p q hA hB =>
      cases h
      have hA' := collKey_prim hA
      obtain ⟨A', B', es, d, rfl, h1, h2, hd, hes, f, hn⟩ := (has_type_map hO hTW).mp hv
      have hx : ∀ e ∈ es, HasV [] (entKey e) (baseTy A) ∧ HasV [] (entVal e) (baseTy B) := by
        rintro ⟨a, b⟩ hm
        exact ⟨collPrim_hasV hO hA' (has_type_base hO hTW _ (hes a b hm).1),
          collPrim_hasV hO hB (has_type_base hO hTW _ (hes a b hm).2)⟩
      exact ⟨p, q, rfl, hA, hB, h1.trans (collPrim_resolve hO hA'), h2.trans (collPrim_resolve hO hB),
        collPrim_hasV hO hB (has_type_base hO hTW _ hd), hx, nodup_of_distinct_pk hO
          (fun x hm => (collPrim_has (T := fun _ _ => none) (Cd := { code := fun _ _ => False }) hA'
            (entKeys_hasV hx x hm)).2) hn⟩
    · cases h
  · cases h

theorem collV_cases {v : Value} {T : Ty} {k : LK} (h : CollV v T k) :
    (∃ A xs E p, v = .SetV A xs ∧ T = .SetType E ∧ k = .mset (some E) p.lk ∧
      collPrim E = some p ∧ erase A = E ∧ (∀ x ∈ xs, HasV [] x E) ∧ xs.Nodup) ∨
    ∃ A B es d E F p q, v = .MapV A B es d ∧ T = .MapType E F ∧ k = .mmap (some E) (some F) p.lk q.lk ∧
      collKey E = some p ∧ collPrim F = some q ∧ erase A = E ∧ erase B = F ∧ HasV [] d F ∧
      (∀ e ∈ es, HasV [] (entKey e) E ∧ HasV [] (entVal e) F) ∧ (map_keys es).Nodup := by
  unfold CollV at h
  split at h
  · obtain ⟨p, rfl, h⟩ := h
    exact .inl ⟨_, _, _, _, rfl, rfl, rfl, h⟩
  · obtain ⟨p, q, rfl, h⟩ := h
    exact .inr ⟨_, _, _, _, _, _, _, _, rfl, rfl, rfl, h⟩
  · exact h.elim

/-- The witness is of its kind, where `Cd.coll` holds of what the semantics finds distinct. -/
theorem collV_has {T : Id → List Ty → Option (Id × List LK)} {Cd : Vals} {O : Oracle} (hO : O.Sound)
    {P : Program} (hc : Cd.DistColl O P) {v : Value} {U : Ty} {k : LK} (h : CollV v U k) :
    Has T Cd k v := by
  rcases collV_cases h with ⟨A, xs, E, p, rfl, rfl, rfl, hE, hA, hx, hn⟩ |
    ⟨A, B, es, d, E, F, p, q, rfl, rfl, rfl, hE, hF, hA, hB, hd, hes, hn⟩
  · refine .mset (fun x hm => (collPrim_has hE (hx x hm)).1) ?_ (prims_distinct_of_nodup hn)
      (hc _ ⟨0, distinct_of_nodup_pk hO (fun x hm => (collPrim_has (T := T) (Cd := Cd) hE (hx x hm)).2) hn⟩)
    rintro _ ⟨⟩
    exact hA
  · have hE' := collKey_prim hE
    refine .mmap (fun a b hab => (collPrim_has hE' (hes _ hab).1).1)
      (fun a b hab => (collPrim_has hF (hes _ hab).2).1) (collPrim_has hF hd).1 ?_ ?_
      (prims_distinct_of_nodup (hn))
      (hc _ ⟨0, distinct_of_nodup_pk hO (fun x hm => let ⟨b, hb⟩ := mem_map_keys_iff.mp hm
        (collPrim_has (T := T) (Cd := Cd) hE' (hes _ hb).1).2) hn⟩)
    · rintro _ ⟨⟩
      exact hA
    · rintro _ ⟨⟩
      exact hB

/-- A set of primitive values of one kind is related to itself, of any stored type. -/
theorem vk_mset_self {K : CMap} {C : Codes} {CT : DCodes} {p : PK} {A : Option Ty} {B B' : Ty}
    {xs : List Value} (h : ∀ x ∈ xs, p.ofV x) :
    VK K C (.mset A p.lk) (.SetV B xs) (.SetV B' xs) CT := by
  simp only [VK]
  exact ⟨fun x hx => ⟨x, hx, vk_pk.mpr ⟨h x hx, rfl⟩⟩, fun x hx => ⟨x, hx, vk_pk.mpr ⟨h x hx, rfl⟩⟩⟩

/-- Entries of primitive keys and values represent themselves. -/
theorem repVE_prims {rep : Id → List Ty → List Value → List Value} : ∀ {es : List MapEntry},
    (∀ a b, MapEntry.MapEntry a b ∈ es → IsPrim a = true ∧ IsPrim b = true) → RepVE rep es es
  | [], _ => .nil
  | .MapEntry _ _ :: _, h =>
    .cons (.leaf (isLeaf_prim (h _ _ (.head _)).1)) (.leaf (isLeaf_prim (h _ _ (.head _)).2))
      (repVE_prims fun a b hm => h a b (.tail _ hm))

/-- `vk_pk` of the relation that chooses no representatives. -/
theorem own_vk_pk {K : CMap} {C : Codes} {CT : DCodes} {p : PK} {v v' : Value} :
    Own.VK K C p.lk v v' CT ↔ p.ofV v ∧ v' = v := by
  cases p <;> simp only [PK.lk, Own.VK, PK.ofV]

/-- At a kind of primitive values the lowering chooses no representatives. -/
theorem vk_of_own_prim {K : CMap} {C : Codes} {CT : DCodes} {k : LK} (hk : k.primLike = true)
    {v v' : Value} (h : Own.VK K C k v v' CT) : VK K C k v v' CT := by
  cases k <;> simp_all [LK.primLike, VK, Own.VK]

/-- At kinds of primitive values a map of primitive entries is related as it is. -/
theorem lookRel_of_prims {K : CMap} {C : Codes} {CT : DCodes} {k1 k2 : LK} (h1 : k1.primLike = true)
    (h2 : k2.primLike = true) {A0 B0 : Option Ty} {A B A' B' : Ty} {es es' : List MapEntry}
    {d d' : Value} (hes : ∀ a b, MapEntry.MapEntry a b ∈ es → IsPrim a = true ∧ IsPrim b = true)
    (hd : IsPrim d = true) (ht : tabAt A0 k1 = none)
    (h : VK K C (.mmap A0 B0 k1 k2) (.MapV A B es d) (.MapV A' B' es' d') CT) :
    LookRel (fun x y => VK K C k1 x y CT) (fun x y => VK K C k2 x y CT) es d es' d' := by
  simp only [VK] at h
  obtain ⟨u, hu, h⟩ := h
  cases repV_det hu (.map (repVE_prims hes) (.leaf (isLeaf_prim hd)))
  simp only [Own.VK] at h
  exact lookRel_mono (fun _ _ => vk_of_own_prim h1) (fun _ _ => vk_of_own_prim h2)
    ((mapLooks_none ht).mp h.2)

/-- The lowering of a map of primitive keys and values has a stored type of keys of its kind
(`CMap.KeyTag`). -/
theorem keyTag_of_prims {K : CMap} {C : Codes} {CT : DCodes} {k1 k2 : LK} {A0 B0 : Option Ty}
    {A B A' B' : Ty} {es es' : List MapEntry} {d d' : Value}
    (hes : ∀ a b, MapEntry.MapEntry a b ∈ es → IsPrim a = true ∧ IsPrim b = true)
    (hd : IsPrim d = true) (h : VK K C (.mmap A0 B0 k1 k2) (.MapV A B es d) (.MapV A' B' es' d') CT) :
    K.KeyTag A0 A' := by
  simp only [VK] at h
  obtain ⟨u, hu, h⟩ := h
  cases repV_det hu (.map (repVE_prims hes) (.leaf (isLeaf_prim hd)))
  exact h.1

/-- A map of primitive keys and values of one kind each is related to itself, where the lowering gives its
stored type of keys (`CMap.KeyTag`). -/
theorem vk_mmap_self {K : CMap} {C : Codes} {CT : DCodes} {p q : PK} {A B : Option Ty}
    {A1 B1 A2 B2 : Ty} {es : List MapEntry} {d : Value}
    (h : ∀ a b, MapEntry.MapEntry a b ∈ es → p.ofV a ∧ q.ofV b) (hd : q.ofV d)
    (hT : K.KeyTag A A2) : VK K C (.mmap A B p.lk q.lk) (.MapV A1 B1 es d) (.MapV A2 B2 es d) CT := by
  simp only [VK]
  have hm : ∀ a, q.ofV (mget es d a) := fun a => by
    rcases mget_mem es d a with h' | ⟨_, hm, -⟩
    · rw [h']; exact hd
    · exact (h _ _ hm).2
  have hk : ∀ a ∈ entryKeys es, p.ofV a := fun a ha => by
    obtain ⟨w, hm⟩ := entryKeys_mem ha
    exact (h _ _ hm).1
  refine ⟨_, .map (repVE_prims fun a b hm => ⟨isPrim_ofV (h a b hm).1, isPrim_ofV (h a b hm).2⟩)
    (.leaf (isLeaf_prim (isPrim_ofV hd))), ?_⟩
  simp only [Own.VK]
  refine ⟨hT, ?_⟩
  cases hL : tabAt A p.lk
  · exact (mapLooks_none hL).mpr ⟨own_vk_pk.mpr ⟨hd, rfl⟩,
      fun a ha _ => ⟨a, own_vk_pk.mpr ⟨hk a ha, rfl⟩, own_vk_pk.mpr ⟨hm a, rfl⟩⟩,
      fun a ha => ⟨a, .prim (isPrim_ofV (hk a ha)), own_vk_pk.mpr ⟨hk a ha, rfl⟩,
        own_vk_pk.mpr ⟨hm a, rfl⟩⟩,
      fun a b hab => ⟨b, own_vk_pk.mpr ⟨(h a b hab).2, rfl⟩⟩⟩
  · exact (mapLooks_some hL).mpr ⟨fun a' ha => ⟨a', .prim (tabAt_prim hL ha), Own.vk_tab_refl hL (by cases p <;> rfl) ha,
        by rw [mgetK_prim (tabAt_prim hL ha)]; exact own_vk_pk.mpr ⟨hm a', rfl⟩⟩,
      fun a ha _ => ⟨a, Own.vk_tab_mem (K := K) (C := C) (CT := CT) hL (own_vk_pk.mpr ⟨hk a ha, rfl⟩),
        own_vk_pk.mpr ⟨hk a ha, rfl⟩, by rw [mgetK_prim (isPrim_ofV (hk a ha))]; exact own_vk_pk.mpr ⟨hm a, rfl⟩⟩,
      fun a ha => .inl (Own.vk_tab_mem (K := K) (C := C) (CT := CT) hL (own_vk_pk.mpr ⟨hk a ha, rfl⟩)),
      ⟨d, own_vk_pk.mpr ⟨hd, rfl⟩⟩, fun a b hab => ⟨b, own_vk_pk.mpr ⟨(h a b hab).2, rfl⟩⟩⟩

/-- A set or a map of the query is no primitive value. -/
theorem collV_np {v : Value} {U : Ty} {k : LK} (h : CollV v U k) : ¬IsPrim v = true := by
  rcases collV_cases h with ⟨_, _, _, _, rfl, -⟩ | ⟨_, _, _, _, _, _, _, _, rfl, -⟩ <;>
    simp [IsPrim]

theorem collV_noClo {v : Value} {U : Ty} {k : LK} (h : CollV v U k) : contains_function v = false := by
  have hp : ∀ {E : Ty} {p : PK} {x : Value}, collPrim E = some p → HasV [] x E →
      contains_function x = false := fun hE hx =>
    pk_noClo (collPrim_has (T := fun _ _ => none) (Cd := { code := fun _ _ => False }) hE hx).2
  rcases collV_cases h with ⟨_, _, _, _, rfl, -, -, hE, -, hx, -⟩ |
    ⟨_, _, es, _, _, _, _, _, rfl, -, -, hE, hF, -, -, hd, hes, -⟩ <;>
    simp only [contains_function, Bool.or_eq_false_iff]
  · refine Bool.eq_false_iff.mpr fun hc => ?_
    obtain ⟨x, hm, hc⟩ := any_contains_function_iff.mp hc
    simp [hp hE (hx x hm)] at hc
  · refine ⟨Bool.eq_false_iff.mpr fun hc => ?_, hp hF hd⟩
    obtain ⟨a, b, hm, hc⟩ := any_contains_function_map_iff.mp hc
    have h1 := hp (collKey_prim hE) (hes _ hm).1
    have h2 := hp hF (hes _ hm).2
    simp only [entKey, entVal] at h1 h2
    simp [h1, h2] at hc

/-- The witness is of its type, in any program. -/
theorem collV_has_type {O : Oracle} (hO : O.Sound) {P : Program} (hTW : O.TypingWF P) {E : Env}
    {v : Value} {U : Ty} {k : LK} (h : CollV v U k) : O.has_type P E v U = true := by
  rcases collV_cases h with ⟨A, xs, G, p, rfl, rfl, rfl, hE, hA, hx, hn⟩ |
    ⟨A, B, es, d, G, F, p, q, rfl, rfl, rfl, hE, hF, hA, hB, hd, hes, hn⟩
  · have hb : baseTy G = G := by cases G <;> first | rfl | simp [collPrim] at hE
    refine (has_type_set hO hTW).mpr ⟨A, xs, rfl, ?_, fun x hm => collPrim_has_type hO hE (hx x hm),
      0, distinct_of_nodup_pk hO (fun x hm => (collPrim_has (T := fun _ _ => none)
        (Cd := { code := fun _ _ => False }) hE (hx x hm)).2) hn⟩
    rw [collPrim_resolve hO (p := p) (by rw [hb]; exact hE), hb, hA]
  · have hE' := collKey_prim hE
    have hb : baseTy G = G := by cases G <;> first | rfl | simp [collPrim] at hE'
    have hb' : baseTy F = F := by cases F <;> first | rfl | simp [collPrim] at hF
    refine (has_type_map hO hTW).mpr ⟨A, B, es, d, rfl, ?_, ?_, collPrim_has_type hO hF hd,
      fun a b hab => ⟨collPrim_has_type hO hE' (hes _ hab).1, collPrim_has_type hO hF (hes _ hab).2⟩,
      0, distinct_of_nodup_pk hO (fun x hm => (collPrim_has (T := fun _ _ => none)
        (Cd := { code := fun _ _ => False }) hE' (entKeys_hasV hes x hm)).2) hn⟩
    · rw [collPrim_resolve hO (p := p) (by rw [hb]; exact hE'), hb, hA]
    · rw [collPrim_resolve hO (p := q) (by rw [hb']; exact hF), hb', hB]

/-- The lowering of the witness, which is itself up to its stored types, is one, of its type in the
query. -/
theorem collV_low {cd : Value → Int} {CT : DCodes} {K : CMap} {C : Codes} {D : List Data} {v : Value}
    {U : Ty} {k : LK} (h : CollV v U k) :
    VK K C k v (lowerV cd K v) CT ∧ HasV D (lowerV cd K v) U ∧ CollV (lowerV cd K v) U k := by
  have h0 := h
  rcases collV_cases h with ⟨A, xs, G, p, rfl, rfl, rfl, hE, hA, hx, hn⟩ |
    ⟨A, B, es, d, G, F, p, q, rfl, rfl, rfl, hE, hF, hA, hB, hd, hes, hn⟩
  · obtain ⟨hF, hQ, -⟩ := collPrim_frag (D := D) hE
    have he : erase (erase A) = G := by rw [hA, erase_frag hF]
    simp only [lowerV]
    exact ⟨vk_mset_self fun x hm => (collPrim_has (T := fun _ _ => none) (Cd := { code := fun _ _ => False }) hE
        (hx x hm)).2,
      hasV_set_of' he hF (.inl hQ) fun x hm => collPrim_any hE (hx x hm), p, rfl, hE, he, hx, hn⟩
  · have hE' := collKey_prim hE
    obtain ⟨hFA, hEA, -⟩ := collPrim_frag (D := D) hE'
    obtain ⟨hFB, hEB, -⟩ := collPrim_frag (D := D) hF
    have he : erase (erase A) = G := by rw [hA, erase_frag hFA]
    have he' : erase (erase B) = F := by rw [hB, erase_frag hFB]
    simp only [lowerV]
    exact ⟨vk_mmap_self (fun a b hab =>
          ⟨(collPrim_has (T := fun _ _ => none) (Cd := { code := fun _ _ => False }) hE' (hes _ hab).1).2,
            (collPrim_has (T := fun _ _ => none) (Cd := { code := fun _ _ => False }) hF (hes _ hab).2).2⟩)
        (collPrim_has (T := fun _ _ => none) (Cd := { code := fun _ _ => False }) hF hd).2
        (K.keyTag_stored fun T hT => by cases hT; exact he),
      hasV_map_of' he he' hFA hFB (.inl (collKey_inf hE)) hEA hEB
        (collKey_finFree hE) (collPrim_any hF hd)
        fun e hm => ⟨collPrim_any hE' (hes e hm).1, collPrim_any hF (hes e hm).2⟩,
      p, q, rfl, hE, hF, he, he', hd, hes, hn⟩

/-- What a set or a map of the query is related to at its kind, it is related to at `.any`. -/
theorem collV_any {K : CMap} {C : Codes} {CT : DCodes} {v v' : Value} {U : Ty} {k : LK}
    (h : CollV v U k) (hv : VK K C k v v' CT) : VK K C .any v v' CT := by
  refine vk_any.mpr (.kind ?_ ?_ hv) <;>
  rcases collV_cases h with ⟨_, _, _, p, -, -, rfl, -⟩ | ⟨_, _, _, _, _, _, p, q, -, -, rfl, hp, -⟩
  · rfl
  · rfl
  · cases p <;> rfl
  · unfold collKey at hp
    split at hp <;> cases hp <;> cases q <;> rfl

/-- `collV_low` of the lowering along a type. -/
theorem collV_lowT {cs : List Constructor} {ss : List ADTSort} {cd : Ty → Value → Int} {CT : DCodes}
    {K : CMap} {C : Codes} {v : Value} {T U : Ty} {k : LK} (h : CollV v U k) :
    VK K C k v (lowerT cs ss cd K T v) CT := by
  have hn : contains_function v = false := collV_noClo h
  rw [lowOf_noClo (fun _ => 0) (lowerT_low cs ss cd K T v) hn]
  exact (collV_low (D := []) h).1

/-- A set or a map of the query is of no sort. -/
theorem collV_not_adt {O : Oracle} (hO : O.Sound) {P : Program} (hTW : O.TypingWF P) {v : Value}
    {U : Ty} {k : LK} (h : CollV v U k) {E : Env} {s : Id} {tps : List Ty}
    (ht : O.has_type P E v (.ADTType s tps) = true) : False := by
  (rw [(hTW.so hO).has_type] at ht <;> try twf)
  rcases collV_cases h with ⟨_, _, _, _, rfl, -⟩ | ⟨_, _, _, _, _, _, _, _, rfl, -⟩ <;> simp at ht

end Inox.Joined
