/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Lowered.CollOps
public import Inox.TypedTerms.SetParts
import all Inox.Semantics
import all Cpc.Logos
import all Cpc.LogosTerm
import all Cpc.Parser
import all Cpc.Proofs.Canonical.Maps
import all Cpc.Proofs.TypePreservation.Predicates
import all Cpc.SmtEval
import all Cpc.SmtModelDefs
import all Cpc.SmtValueOrder
import all Logos.Parser.Core
import all Logos.Parser.Datatypes
import all Logos.Sexp

@[expose] public section


/-!
# The typing of a map from its parts

A map is of a type of maps where its default and the values of its entries are of the type of the
values and the keys of the entries are of that of the keys (`mapIs_typed`). `MapIs` says so of a
term, and holds of a constant map of a typed value (`mapIs_const`), of a map that has a typed value
at a typed key of one for which it holds (`mapIs_store`), and of the lowerings of a typed map
(`mapIs_of_typed`).

The value of the input that an updated map is the lowering of has the new entry in place of that of the
same key, which is the one that its lowering has: the lowering keeps the equality of the keys
(`KeyOk`), which are of a first-order type.
-/

namespace Inox.TypedTerms

open Eo SmtEval Smtm Inox.Fresh Inox.Extend Inox.Bridge Inox.Semantics Inox.Lowered Inox.Joined

set_option linter.unusedSectionVars false

/-! ## Lookups -/

open Classical in
/-- The lookups of a map with an entry before the others. -/
theorem mget_cons {a v d b : Value} {xs : List MapEntry} :
    mget (.MapEntry a v :: xs) d b = if canonD b = canonD a then v else mget xs d b := by
  by_cases h : canonD b = canonD a
  · simp [mget, Lowered.keyCls, entryKey, clsVal, entryVal, h]
  · simp [mget, Lowered.keyCls, entryKey, h, Ne.symm h]

/-- Putting related keys and values in maps of related lookups, where the second keeps the entries
that the new one shadows. -/
theorem lookRel_cons {Rk Rw : Value → Value → Prop} (hk : KeepsD Rk) (hl : LeftD Rk)
    {xs xs' : List MapEntry} {d d' a a' v v' : Value} (fk : ∀ a ∈ entryKeys xs, FoV a)
    (h : LookRel Rk Rw xs d xs' d') (fa : FoV a) (ha : Rk a a') (hv : Rw v v') :
    LookRel Rk Rw (.MapEntry a v :: xs.filter (keyOut a)) d (.MapEntry a' v' :: xs') d' := by
  refine ⟨h.1, fun b hb hn => ?_, fun b' hb => ?_, fun x y hm => ?_⟩
  · rw [mget_put] at hn ⊢
    by_cases hc : canonD b = canonD a
    · refine ⟨a', hl _ _ _ ha hc.symm, ?_⟩
      rw [mget_cons, ite_eq_left hc, ite_eq_left rfl]; exact hv
    · rw [ite_eq_right hc] at hn ⊢
      have hm : b ∈ entryKeys xs := (entryKeys_put hb).resolve_left fun h => hc (h ▸ rfl)
      obtain ⟨b', r1, r2⟩ := h.2.1 b hm hn
      refine ⟨b', r1, ?_⟩
      rwa [mget_cons, ite_eq_right fun h => hc ((hk _ _ _ _ (fk b hm) fa r1 ha).mpr h)]
  · simp only [map_keys, List.mem_cons] at hb
    rcases hb with rfl | hb
    · refine ⟨a, fa, ha, ?_⟩
      rwa [mget_put, mget_cons, ite_eq_left rfl, ite_eq_left rfl]
    · obtain ⟨b, fb, r1, r2⟩ := h.2.2.1 b' hb
      refine ⟨b, fb, r1, ?_⟩
      rw [mget_put, mget_cons]
      by_cases hc : canonD b = canonD a
      · rwa [ite_eq_left hc, ite_eq_left ((hk _ _ _ _ fb fa r1 ha).mp hc)]
      · rwa [ite_eq_right hc, ite_eq_right fun h => hc ((hk _ _ _ _ fb fa r1 ha).mpr h)]
  · rcases List.mem_cons.mp hm with hm | hm
    · cases hm; exact ⟨v, hv⟩
    · exact h.2.2.2 x y hm

/-- Where the keys of a map are of distinct normal forms, those of the map that a put gives are too. -/
theorem nodup_put {a v : Value} : ∀ {xs : List MapEntry}, ((entryKeys xs).map canonD).Nodup →
    ((entryKeys (.MapEntry a v :: xs.filter (keyOut a))).map canonD).Nodup := by
  classical
  suffices h : ∀ {xs : List MapEntry}, ((entryKeys xs).map canonD).Nodup →
      canonD a ∉ (entryKeys (xs.filter (keyOut a))).map canonD by
    intro xs hn
    simp only [map_keys, List.map_cons, List.nodup_cons]
    exact ⟨h hn, hn.sublist ((keys_sublist List.filter_sublist).map _)⟩
  intro xs
  induction xs with
  | nil => simp [map_keys]
  | cons e xs ih =>
    obtain ⟨k, w⟩ := e
    intro hn
    simp only [map_keys, List.map_cons, List.nodup_cons] at hn
    by_cases hk : canonD k = canonD a
    · rw [List.filter_cons_of_neg (by simp [keyOut, keyIs, entryKey, hk])]
      exact ih hn.2
    · rw [List.filter_cons_of_pos (by simp [keyOut, keyIs, entryKey, hk])]
      simp only [map_keys, List.map_cons, List.mem_cons, not_or]
      exact ⟨Ne.symm hk, ih hn.2⟩

/-! ## The kinds of the entries -/

/-- The kinds of the keys and of the values of a map of the kind `k`. -/
def mapKinds : LK → Option (LK × LK)
  | .mmap _ _ a b => some (a, b)
  | .any => some (.any, .any)
  | _ => none

/-- The stored type of the keys of a map of the kind `k`, where it is known. -/
def mapTag : LK → Option Ty
  | .mmap A _ _ _ => A
  | _ => none

theorem vk_mapKinds {K : CMap} {C : Codes} (hrp : C.Plain) {CT : DCodes} {k a b : LK}
    (hk : mapKinds k = some (a, b)) {A B A' B' : Ty} (ht : K.KeyTag (mapTag k) A')
    (hnt : tabAtB (mapTag k) a = false) {xs ys : List MapEntry} {d e : Value}
    (h : LookRel (fun x y => VK K C a x y CT) (fun x y => VK K C b x y CT) xs d ys e) :
    VK K C k (.MapV A B xs d) (.MapV A' B' ys e) CT := by
  cases k <;> simp only [mapKinds, reduceCtorEq, Option.some.injEq, Prod.mk.injEq] at hk
  · obtain ⟨rfl, rfl⟩ := hk
    exact vk_sub (k := .mmap none none .any .any) rfl ((vk_mmap_plain hrp).mpr ⟨K.keyTag_none _,
      (mapLooks_none (by simp [Lowered.tabAt, tabAtB])).mpr h⟩)
  · obtain ⟨rfl, rfl⟩ := hk
    exact (vk_mmap_plain hrp).mpr ⟨ht, (mapLooks_none (by simp only [mapTag] at hnt; simp [Lowered.tabAt, hnt])).mpr h⟩

/-- The kinds of typing symbols whose maps say of their keys that they are typed at the kind `a`, and
of their values that they are at the kind `b`. -/
def mapSymKind (a b : LK) : LK → Bool
  | .mmap A _ a' b' => a'.noFn && b'.noFn && kindLe a' a && kindLe b' b && !tabAtB A a'
  | _ => false

theorem mapSymKind_noFn {a b k : LK} (h : mapSymKind a b k = true) : k.noFn = true := by
  cases k <;> simp_all [mapSymKind, LK.noFn]

variable [FunTyping] [FunCodes]

/-- The checks of the keys of maps: `ok` accepts types and kinds of keys, and `tag` a stored type of keys,
where it is known, with the type of the lowered ones. -/
structure KeyChk where
  ok : List TypeBinding → Ty → LK → Bool
  tag : Option Ty → Ty → Bool

instance : CoeFun KeyChk fun _ => List TypeBinding → Ty → LK → Bool := ⟨KeyChk.ok⟩

/-- The types and the kinds that `key` accepts are those of keys that a put finds: they are first-order,
the semantics compares them by their normal forms, and so it does what they are lowered to. The stored
types that it accepts are lowered to the types that it accepts them with. -/
def KeyOk (O : Oracle) (P : Program) (K : CMap) (C : Codes)
    (key : KeyChk) : Prop :=
  (∀ A A', key.tag A A' = true → K.KeyTag A A') ∧ ∀ tenv U k, key tenv U k = true →
    (∀ bs a, O.has_type P (.Env tenv bs) a U = true → FoV a) ∧
    (∀ bs a b, O.has_type P (.Env tenv bs) a U = true → O.has_type P (.Env tenv bs) b U = true →
      EqC O P a b) ∧
    ∀ CT, KeepsD fun x y => VK K C k x y CT

/-! ## The entries -/

variable {D : List Data} {O : Oracle} {P : Program} {K : CMap} {C : Codes} {CT : DCodes}
  {M : SmtModel} {full : Bool}

/-- `z` has the value of a map whose lookups are the lowerings, at the kinds `a` and `b`, of those of
entries whose keys are of the type `U` and whose values are of the type `W`, as is the default; where
`full` says so, it is of the types `A` and `B` of the query too, with codes that the dispatchers
accept. Where the keys are of a finite sort, its value is canonical, so that a store gives it the
value of the map with the entry first. -/
def MapIs (D : List Data) (O : Oracle) (P : Program) (K : CMap) (C : Codes) (CT : DCodes)
    (full : Bool) (M : SmtModel) (E : Env) (a b : LK) (z : SmtTerm) (U W A B : Ty) : Prop :=
  ∃ xs d ys e, __smtx_model_eval M z = trV D (.MapV A B ys e) ∧
    (∀ x y, MapEntry.MapEntry x y ∈ xs → O.has_type P E x U = true ∧ O.has_type P E y W = true) ∧
    O.has_type P E d W = true ∧ ((entryKeys xs).map canonD).Nodup ∧
    LookRel (fun x y => VK K C a x y) (fun x y => VK K C b x y) xs d ys e ∧
    (full = true → HasV D (.MapV A B ys e) (.MapType A B) ∧
      LookRel (fun x y => VK K C a x y CT) (fun x y => VK K C b x y CT) xs d ys e) ∧
    (finKey (trT D (erase A)) = true → __smtx_value_canonical default (trV D (.MapV A B ys e)) = true)

/-- The map of entries is canonical if its keys are of a finite sort, where its default and its
values are those of typed values. -/
theorem mapV_canonical_of (hD : DataOk D) {A B : Ty} (hk : Inox.Bridge.KeyOk D A B) {d : SmtValue}
    {es : List (SmtValue × SmtValue)} (hd : ∃ u, HasV D u B ∧ trV D u = d)
    (hes : ∀ p ∈ es, ∃ u, HasV D u B ∧ trV D u = p.2) :
    finKey (trT D A) = true → __smtx_value_canonical default (.Map (mapV (trT D A) d es)) = true := by
  intro hT
  rcases hk with hi | hf
  · rw [hi.finKey] at hT; cases hT
  obtain ⟨u, hu, rfl⟩ := hd
  have hu' := agrees_trV hD default u B hu
  exact (mapV_fin_ok default hf.1 hf.2 hu'.1 hu'.2 fun p hp => by
    obtain ⟨u, hu, hp'⟩ := hes p hp
    rw [← hp']
    exact agrees_trV hD default u B hu).2

/-- A constant map of a typed value. -/
theorem mapIs_const (hD : DataOk D) {E : Env} {a b : LK} {U W A B : Ty} {z : SmtTerm} {s : SmtValue}
    (hT : FragTy D (.MapType A B))
    (hz : ∀ v, HasV D v B → s = trV D v → __smtx_model_eval M z = trV D (.MapV A B [] v))
    (h : ElemTyped D O P K C CT full E b W B s) : MapIs D O P K C CT full M E a b z U W A B := by
  obtain ⟨⟨u, hu, rfl⟩, v, w, hw, hf, hty, hr⟩ := h
  simp only [FragTy] at hT
  refine ⟨[], v, [], w, by rw [hz u hu rfl, trV, trV, hw], by simp, hty, by simp [map_keys], lookRel_nil hr,
    fun h => ?_, fun h => ?_⟩
  · exact ⟨hasV_map_of hT.1 hT.2.1 hT.2.2.1 hT.2.2.2.1 hT.2.2.2.2.1 hT.2.2.2.2.2 (hf h).1 (by simp),
      lookRel_nil (hf h).2⟩
  · rw [erase_frag hT.1] at h
    rw [trV, erase_frag hT.1]
    exact mapV_canonical_of hD hT.2.2.1 ⟨u, hu, hw.symm⟩ (by simp [trEs]) h

/-- A map that has a typed value at a typed key of a map of typed entries. -/
theorem mapIs_store (hrp : C.Plain) (hD : DataOk D) {tenv : List TypeBinding} {bs : List Binding} {a b : LK} {U W A B : Ty}
    {m k v : SmtTerm} {key : KeyChk} (hkey : KeyOk O P K C key)
    (hU : key tenv U a = true)
    (hm : MapIs D O P K C CT full M (.Env tenv bs) a b m U W A B)
    (hk : ElemTyped D O P K C CT full (.Env tenv bs) a U A (__smtx_model_eval M k))
    (hv : ElemTyped D O P K C CT full (.Env tenv bs) b W B (__smtx_model_eval M v)) :
    MapIs D O P K C CT full M (.Env tenv bs) a b (.store m k v) U W A B := by
  obtain ⟨xs, d, ys, e, he, hx, hd, hn, hr, hf, hc⟩ := hm
  obtain ⟨⟨u, hu, hux⟩, x, x', hx', hfx, htx, hrx⟩ := hk
  obtain ⟨⟨u', hu', huy⟩, y, y', hy', hfy, hty, hry⟩ := hv
  rw [trV] at hc
  have hxk : finKey (trT D (erase A)) = true → trV D x' ∈ keysOf (trT D (erase A)) := fun h => by
    rw [erase_frag (hasV_fragTy hu)] at h ⊢
    rw [hx', ← hux]
    exact mem_keysOf h (agrees_trV hD default u A hu).1
  have hvc : finKey (trT D (erase A)) = true → __smtx_value_canonical default (trV D y') = true :=
    fun _ => by rw [hy', ← huy]; exact (agrees_trV hD default u' B hu').2
  obtain ⟨hfo, -, hks⟩ := hkey.2 tenv U a hU
  have fk : ∀ c ∈ entryKeys xs, FoV c := fun c hc =>
    let ⟨_, h⟩ := entryKeys_mem hc; hfo bs c (hx _ _ h).1
  refine ⟨.MapEntry x y :: xs.filter (keyOut x), d, .MapEntry x' y' :: ys, e, ?_, fun p q h => ?_, hd,
    nodup_put hn, lookRel_cons (hks _) (vk_leftD hrp a) fk hr (hfo bs x htx) hrx hry, fun h => ⟨?_,
      lookRel_cons (hks _) (vk_leftD hrp a) fk (hf h).2 (hfo bs x htx) (hfx h).2 (hfy h).2⟩, ?_⟩
  · rw [__smtx_model_eval.eq_def]
    simp only
    rw [he, ← hx', ← hy', trV, store_mapV default hc hxk hvc, trV, trEs]
  · rcases List.mem_cons.mp h with h | h
    · cases h; exact ⟨htx, hty⟩
    · exact hx p q (List.mem_of_mem_filter h)
  · have hF := hasV_fragTy (hf h).1
    obtain ⟨_, _, _, _, hv, -, -, -, -, -, hde, hes⟩ := hasV_map (hf h).1
    cases hv
    simp only [FragTy] at hF
    refine hasV_map_of hF.1 hF.2.1 hF.2.2.1 hF.2.2.2.1 hF.2.2.2.2.1 hF.2.2.2.2.2 hde fun p hp => ?_
    rcases List.mem_cons.mp hp with rfl | hp
    · exact ⟨(hfx h).1, (hfy h).1⟩
    · exact hes p hp
  · rw [trV, trEs]
    exact mapV_cons_canonical default hc hvc

section
variable (hO : O.Sound) (hTW : O.Answered)
include hO hTW

/-- The map of a term that has the value of a lowering of a typed map. -/
theorem mapIs_of_typed (hrp : C.Plain) {C' : Codes} (hle : CodesLe C' C) {tenv : List TypeBinding}
    {bs : List Binding} {U W A B : Ty} {z : SmtTerm} {k a b : LK}
    {key : KeyChk} (hkey : KeyOk O P K C key) (hU : key tenv U a = true)
    (hD : DataOk D) (hk : mapSymKind a b k = true) {v v' w : Value}
    (h : LTyped O P K C' (.Env tenv bs) k (.MapType U W) v v') (hw : HasV D w (.MapType A B))
    (he : __smtx_model_eval M z = trV D w) (hvw : trV D v' = trV D w) :
    MapIs D O P K C CT false M (.Env tenv bs) a b z U W A B := by
  obtain ⟨kt, vt, xs, d, rfl, -, -, hd, hx, n, hdis⟩ := (has_type_map hO hTW).mp h.1
  cases k <;> simp only [mapSymKind, Bool.false_eq_true, Bool.and_eq_true] at hk
  obtain ⟨kt', vt', ys, e, rfl, hr⟩ := vk_map h.2
  obtain ⟨A', B', ys', e', rfl, hA', -, hA, -⟩ := hasV_map hw
  have hT : ∀ c ∈ entryKeys xs, O.has_type P (.Env tenv bs) c U = true := fun c hc =>
    let ⟨_, h⟩ := entryKeys_mem hc; (hx _ _ h).1
  obtain ⟨hfo, hEq, -⟩ := hkey.2 tenv U a hU
  classical
  rw [Inox.Bridge.distinct_of_eq hO (κ := canonD) (fun c hc => foV_noClo (hfo bs c (hT c hc)))
    fun p hp q hq => hEq bs p q (hT p hp) (hT q hq) n] at hdis
  have hC : ∀ {k k'}, kindLe k k' = true → ∀ p q, VK K C' k p q → VK K C k' p q := fun hk p q h =>
    vk_mono hle (fun h => by simpa only [codesAt_all] using hle) (kindLe_sound hk h)
  have hz : __smtx_model_eval M z = trV D (.MapV A B ys e) := by
    rw [he, ← hvw]
    rw [trV, trV] at hvw
    rw [trV, trV]
    simp only [SmtValue.Map.injEq] at hvw ⊢
    have ht := congrArg smt_map_default_leaf hvw
    obtain ⟨z1, h1⟩ := mapV_leaf (trT D (erase kt')) (trV D e) (trEs D ys)
    obtain ⟨z2, h2⟩ := mapV_leaf (trT D (erase A')) (trV D e') (trEs D ys')
    rw [h1, h2, SmtMap.default.injEq] at ht
    rw [ht.1, hA', erase_frag hA]
  refine ⟨xs, d, ys, e, hz, hx, hd, by simpa using hdis,
    lookRel_mono (hC hk.1.1.2) (hC hk.1.2)
      ((mapLooks_none (by simp only [Bool.not_eq_true'] at hk; simp [Lowered.tabAt, hk.2])).mp
        (hr.2.look (hle.rep.symm.trans hrp))), fun h => (by cases h),
    fun _ => ?_⟩
  rw [← hz, he]
  exact (agrees_trV hD default _ _ hw).2

/-- A map of typed entries is the lowering of a map of the type of maps. -/
theorem mapIs_typed (hrp : C.Plain) {tenv : List TypeBinding} {bs : List Binding} {U W A B : Ty} {z : SmtTerm}
    {k a b : LK} (hk : mapKinds k = some (a, b))
    {key : KeyChk} (hkey : KeyOk O P K C key) {a' : LK}
    (hU : key tenv U a' = true) (htag : K.KeyTag (mapTag k) A) (hnt : tabAtB (mapTag k) a = false)
    (h : MapIs D O P K C CT full M (.Env tenv bs) a b z U W A B) :
    ∃ v w, __smtx_model_eval M z = trV D w ∧
      (full = true → HasV D w (.MapType A B) ∧ VK K C k v w CT) ∧
      O.has_type P (.Env tenv bs) v (.MapType U W) = true ∧ VK K C k v w := by
  obtain ⟨xs, d, ys, e, he, hx, hd, hn, hr, hf, -⟩ := h
  refine ⟨.MapV (O.resolve tenv U) (O.resolve tenv W) xs d, _, he,
    fun h => ⟨(hf h).1, vk_mapKinds hrp hk htag hnt (hf h).2⟩,
    (has_type_map hO hTW).mpr ⟨_, _, xs, d, rfl, rfl, rfl, hd, hx, 0, ?_⟩, vk_mapKinds hrp hk htag hnt hr⟩
  have hT : ∀ c ∈ entryKeys xs, O.has_type P (.Env tenv bs) c U = true := fun c hc =>
    let ⟨_, h⟩ := entryKeys_mem hc; (hx _ _ h).1
  exact distinct_of_canonD hO hn fun p hp q hq _ _ => (hkey.2 _ _ _ hU).2.1 bs p q (hT p hp) (hT q hq)

/-- A constant map of a typed value is of a type of maps, of any keys: it has none. -/
theorem constMap_typed (hrp : C.Plain) {tenv : List TypeBinding} {bs : List Binding} {U W A B : Ty} {z : SmtTerm}
    {k a b : LK} (hk : mapKinds k = some (a, b)) (htag : K.KeyTag (mapTag k) A)
    (hnt : tabAtB (mapTag k) a = false) (hT : FragTy D (.MapType A B)) {s : SmtValue}
    (hz : ∀ v, HasV D v B → s = trV D v → __smtx_model_eval M z = trV D (.MapV A B [] v))
    (h : ElemTyped D O P K C CT full (.Env tenv bs) b W B s) :
    ∃ v w, __smtx_model_eval M z = trV D w ∧
      (full = true → HasV D w (.MapType A B) ∧ VK K C k v w CT) ∧
      O.has_type P (.Env tenv bs) v (.MapType U W) = true ∧ VK K C k v w := by
  obtain ⟨⟨u, hu, rfl⟩, v, w, hw, hf, hty, hr⟩ := h
  simp only [FragTy] at hT
  exact ⟨.MapV (O.resolve tenv U) (O.resolve tenv W) [] v, .MapV A B [] w,
    by rw [hz u hu rfl, trV, trV, hw],
    fun h => ⟨hasV_map_of hT.1 hT.2.1 hT.2.2.1 hT.2.2.2.1 hT.2.2.2.2.1 hT.2.2.2.2.2 (hf h).1 (by simp),
      vk_mapKinds hrp hk htag hnt (lookRel_nil (hf h).2)⟩,
    (has_type_map hO hTW).mpr ⟨_, _, [], v, rfl, rfl, rfl, hty, by simp, 0,
      by simp [map_keys, distinct_values]⟩, vk_mapKinds hrp hk htag hnt (lookRel_nil hr)⟩

end
end Inox.TypedTerms
