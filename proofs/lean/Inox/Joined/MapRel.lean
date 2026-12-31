/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.CmpEq
public import Inox.Joined.LamTROracle
public import Inox.Joined.TypedEval
import all Cpc.Logos
import all Cpc.LogosTerm
import all Cpc.Parser
import all Cpc.SmtEval
import all Cpc.SmtValueOrder
import all Logos.Parser.Core
import all Logos.Parser.Datatypes
import all Logos.Sexp
import all Inox.Semantics

@[expose] public section


/-!
# Maps of first-order keys by what they give each class of keys

Maps that have each class of first-order keys at most once are related where they map each class to
related values (`tr_map_lookup`), whatever entries of the value of the default they leave out.
-/

namespace Inox.Joined

open Inox.Semantics

variable {Ws : Oracle → Prop} {O : Oracle} {P : Program} {l : Leaf} {K V : Ty}

/-- Maps that have each class of first-order keys at most once, and map the classes to related
values, are related. -/
theorem tr_map_lookup (hK : foTy (pSs P) (foSorts (pCs P) (pSs P)) K = true)
    (hKc : FoKeys P (.MapType K .UnitType)) (hV : CmpP P V)
    {k t k' t' : Ty} {xs ys : List MapEntry} {d d' : Value}
    (ux : ∀ κ, (clsE κ xs).length ≤ 1) (uy : ∀ κ, (clsE κ ys).length ≤ 1)
    (kx : ∀ e ∈ xs, valTy (pCs P) (pSs P) K (entryKey e) = true)
    (ky : ∀ e ∈ ys, valTy (pCs P) (pSs P) K (entryKey e) = true)
    (h : ∀ κ, TRq Ws P l V (lookupK κ xs d) (lookupK κ ys d')) (hd : TRq Ws P l V d d')
    (hok : MapsOk K V k t k' t' xs ys) :
    TRq Ws P l (.MapType K V) (.MapV k t xs d) (.MapV k' t' ys d') := by
  refine .mapS hK (FoKeys.mapK (V := .UnitType) hKc) (.inl (FoKeys.countless hKc)) (fun κ => ?_) hd hok
  have h := h κ
  have ux := ux κ
  have uy := uy κ
  have mx : ∀ e ∈ clsE κ xs, valTy (pCs P) (pSs P) K (entryKey e) = true ∧ eqKey (entryKey e) = κ :=
    fun e he => ⟨kx e (List.mem_filter.mp he).1, by simpa using (List.mem_filter.mp he).2⟩
  have my : ∀ e ∈ clsE κ ys, valTy (pCs P) (pSs P) K (entryKey e) = true ∧ eqKey (entryKey e) = κ :=
    fun e he => ⟨ky e (List.mem_filter.mp he).1, by simpa using (List.mem_filter.mp he).2⟩
  unfold lookupK at h
  generalize clsE κ xs = l1 at h ux mx ⊢
  generalize clsE κ ys = l2 at h uy my ⊢
  match l1, l2, ux, uy with
  | [], [], _, _ => exact .same .nil
  | [.MapEntry a v], [], _, _ => exact .left hV (mx _ (.head _)).1 h
  | [], [.MapEntry b w], _, _ => exact .right hV (my _ (.head _)).1 h
  | [.MapEntry a v], [.MapEntry b w], _, _ =>
    have ha := mx _ (.head _)
    have hb := my _ (.head _)
    exact .same (.cons (.perm hK (FoKeys.mapK hKc) ha.1 hb.1 (eqKey_eq_iff.mp (ha.2.trans hb.2.symm))) h .nil)
  | _ :: _ :: _, _, h, _ => simp at h
  | _, _ :: _ :: _, _, h => simp at h

/-- Generalization of `tr_map_lookup` accepting finite key types when both maps have the same
classes of keys (`hcov`). -/
theorem tr_map_lookup_of_cov (hK : foTy (pSs P) (foSorts (pCs P) (pSs P)) K = true)
    (hKk : FoKeys P K) (hV : CmpP P V)
    {k t k' t' : Ty} {xs ys : List MapEntry} {d d' : Value}
    (hcov : countless K = true ∨ ∀ κ, clsE κ xs = [] ↔ clsE κ ys = [])
    (ux : ∀ κ, (clsE κ xs).length ≤ 1) (uy : ∀ κ, (clsE κ ys).length ≤ 1)
    (kx : ∀ e ∈ xs, valTy (pCs P) (pSs P) K (entryKey e) = true)
    (ky : ∀ e ∈ ys, valTy (pCs P) (pSs P) K (entryKey e) = true)
    (h : ∀ κ, TRq Ws P l V (lookupK κ xs d) (lookupK κ ys d')) (hd : TRq Ws P l V d d')
    (hok : MapsOk K V k t k' t' xs ys) :
    TRq Ws P l (.MapType K V) (.MapV k t xs d) (.MapV k' t' ys d') := by
  refine .mapS hK hKk hcov (fun κ => ?_) hd hok
  have h := h κ
  have ux := ux κ
  have uy := uy κ
  have mx : ∀ e ∈ clsE κ xs, valTy (pCs P) (pSs P) K (entryKey e) = true ∧ eqKey (entryKey e) = κ :=
    fun e he => ⟨kx e (List.mem_filter.mp he).1, by simpa using (List.mem_filter.mp he).2⟩
  have my : ∀ e ∈ clsE κ ys, valTy (pCs P) (pSs P) K (entryKey e) = true ∧ eqKey (entryKey e) = κ :=
    fun e he => ⟨ky e (List.mem_filter.mp he).1, by simpa using (List.mem_filter.mp he).2⟩
  unfold lookupK at h
  generalize clsE κ xs = l1 at h ux mx ⊢
  generalize clsE κ ys = l2 at h uy my ⊢
  match l1, l2, ux, uy with
  | [], [], _, _ => exact .same .nil
  | [.MapEntry a v], [], _, _ => exact .left hV (mx _ (.head _)).1 h
  | [], [.MapEntry b w], _, _ => exact .right hV (my _ (.head _)).1 h
  | [.MapEntry a v], [.MapEntry b w], _, _ =>
    have ha := mx _ (.head _)
    have hb := my _ (.head _)
    exact .same (.cons (.perm hK hKk ha.1 hb.1 (eqKey_eq_iff.mp (ha.2.trans hb.2.symm))) h .nil)
  | _ :: _ :: _, _, h, _ => simp at h
  | _, _ :: _ :: _, _, h => simp at h

/-- Finite-key specialization of `tr_map_lookup_of_cov` when both maps have the same key
classes. -/
theorem tr_map_lookup_same_keys (hK : foTy (pSs P) (foSorts (pCs P) (pSs P)) K = true)
    (hKk : FoKeys P K) (hV : CmpP P V)
    {k t k' t' : Ty} {xs ys : List MapEntry} {d d' : Value}
    (hsame : ∀ κ, clsE κ xs = [] ↔ clsE κ ys = [])
    (ux : ∀ κ, (clsE κ xs).length ≤ 1) (uy : ∀ κ, (clsE κ ys).length ≤ 1)
    (kx : ∀ e ∈ xs, valTy (pCs P) (pSs P) K (entryKey e) = true)
    (ky : ∀ e ∈ ys, valTy (pCs P) (pSs P) K (entryKey e) = true)
    (h : ∀ κ, TRq Ws P l V (lookupK κ xs d) (lookupK κ ys d')) (hd : TRq Ws P l V d d')
    (hok : MapsOk K V k t k' t' xs ys) :
    TRq Ws P l (.MapType K V) (.MapV k t xs d) (.MapV k' t' ys d') :=
  tr_map_lookup_of_cov hK hKk hV (.inr hsame) ux uy kx ky h hd hok

/-- A map that is related to one that has each class of keys at most once has it at most once. -/
theorem trc_cls_le {d d' : Value} {xs ys : List MapEntry} (h : TRCq Ws P l K V d d' xs ys)
    (hy : ys.length ≤ 1) : xs.length ≤ 1 := by
  cases h with
  | same h =>
    cases h with
    | nil => simp
    | cons _ _ t =>
      cases t with
      | nil => simp
      | cons => simp at hy
  | left => simp
  | right => simp

theorem sizeOf_lookupK (κ : Int) (k t : Ty) (xs : List MapEntry) (d : Value) :
    sizeOf (lookupK κ xs d) < sizeOf (Value.MapV k t xs d) := by
  have : sizeOf (lookupK κ xs d) < sizeOf xs + sizeOf d := by
    induction xs with
    | nil => simp [lookupK, clsE]
    | cons e xs ih =>
      rw [lookupK_cons]
      split
      · obtain ⟨a, b⟩ := e
        simp only [entryVal, List.cons.sizeOf_spec, MapEntry.MapEntry.sizeOf_spec]; omega
      · simp only [List.cons.sizeOf_spec]; omega
  simp only [Value.MapV.sizeOf_spec]; omega

/-- What a map gives a class of keys is a value of type-checked closures, where its entries and its
default are. -/
theorem tcva_lookupK {A : Ask} {xs : List MapEntry} {d : Value} (κ : Int)
    (h : ∀ k w, MapEntry.MapEntry k w ∈ xs → TCVA A P K k ∧ TCVA A P V w) (hd : TCVA A P V d) :
    TCVA A P V (lookupK κ xs d) := by
  induction xs with
  | nil => simpa [lookupK, clsE] using hd
  | cons e xs ih =>
    rw [lookupK_cons]
    split
    · obtain ⟨a, b⟩ := e; exact (h a b (.head _)).2
    · exact ih fun k w hm => h k w (.tail _ hm)

theorem lookupK_no_closure {κ : Int} {xs : List MapEntry} {d : Value}
    (h : any_contains_function_map xs = false) (hd : contains_function d = false) :
    contains_function (lookupK κ xs d) = false := by
  induction xs with
  | nil => simpa [lookupK, clsE] using hd
  | cons e xs ih =>
    obtain ⟨a, b⟩ := e
    simp only [any_contains_function_map, Bool.or_eq_false_iff] at h
    rw [lookupK_cons]
    split
    · exact h.1.2
    · exact ih h.2

/-- What the maps give the classes of the keys of the first is related by `R`. -/
def LookR (R : Value → Value → Prop) (xs ys : List MapEntry) (d e : Value) : Prop :=
  ∀ x ∈ xs, R (lookupK (eqKey (entryKey x)) xs d) (lookupK (eqKey (entryKey x)) ys e)

theorem lookupK_of_none {κ : Int} {xs : List MapEntry} {d : Value}
    (h : ∀ x ∈ xs, eqKey (entryKey x) ≠ κ) : lookupK κ xs d = d := by
  have : clsE κ xs = [] := List.filter_eq_nil_iff.mpr fun x hx => by simpa using h x hx
  simp [lookupK, this]

/-- Maps that give each other's classes of keys, and all others, related values do so for every
class. -/
theorem lookR_all {R : Value → Value → Prop} {xs ys : List MapEntry} {d e : Value} (hd : R d e)
    (h : LookR R xs ys d e) (h' : LookR (fun a b => R b a) ys xs e d) (κ : Int) :
    R (lookupK κ xs d) (lookupK κ ys e) := by
  by_cases hx : ∃ x ∈ xs, eqKey (entryKey x) = κ
  · obtain ⟨x, hx, rfl⟩ := hx; exact h x hx
  by_cases hy : ∃ y ∈ ys, eqKey (entryKey y) = κ
  · obtain ⟨y, hy, rfl⟩ := hy; exact h' y hy
  · rw [lookupK_of_none fun x hm he => hx ⟨x, hm, he⟩, lookupK_of_none fun y hm he => hy ⟨y, hm, he⟩]
    exact hd

/-- The elements of a set of a first-order type are distinct up to their normal forms. -/
theorem distinct_fo (hO : O.SoundRest) {n : Int} {T : Ty} (hF : FoTy P T) (hFk : FoKeys P T) :
    ∀ {xs : List Value}, (∀ x ∈ xs, valTy (pCs P) (pSs P) T x = true) →
      distinct_values O P n xs = .Ok true → xs.Pairwise fun a b => canonD a ≠ canonD b
  | [], _, _ => .nil
  | x :: xs, h, hd => by
    classical
    have hx := h x (.head _)
    have hs := set_contains_c hO (n := n) fun y hy =>
      value_eq_canonD hO hF hFk (h y (.tail _ hy)) hx
    simp only [distinct_values, without_functions_eq fun y hy => fo_no_closure hF (h y (.tail _ hy)),
      fo_no_closure hF hx, hs, Bool.false_eq_true, dite_false] at hd
    by_cases hm : ∃ y ∈ xs, canonD y = canonD x
    · simp [hm] at hd
    · simp only [hm, decide_false] at hd
      exact .cons (fun y hy he => hm ⟨y, hy, he.symm⟩)
        (distinct_fo hO hF hFk (fun y hy => h y (.tail _ hy)) (by simpa using hd))

/-- Maps of first-order keys whose keys the semantics finds distinct have each class of keys at most
once. -/
theorem cls_of_distinct (hO : O.SoundRest) (hK : FoTy P K) (hKk : FoKeys P K) {xs : List MapEntry}
    (hx : ∀ x ∈ xs, valTy (pCs P) (pSs P) K (entryKey x) = true) {n : Int}
    (h : distinct_values O P n (map_keys xs) = .Ok true) (κ : Int) : (clsE κ xs).length ≤ 1 := by
  have hk : ∀ {xs : List MapEntry} {k}, k ∈ map_keys xs → ∃ x ∈ xs, entryKey x = k := by
    intro xs
    induction xs with
    | nil => intro k h; cases h
    | cons e xs ih =>
      obtain ⟨a, b⟩ := e
      intro k h
      rcases List.mem_cons.mp h with rfl | h
      · exact ⟨_, .head _, rfl⟩
      · obtain ⟨x, hx, he⟩ := ih h; exact ⟨x, .tail _ hx, he⟩
  have hp := distinct_fo hO hK hKk (fun k hm => by obtain ⟨x, hm', rfl⟩ := hk hm; exact hx x hm') h
  clear h hx
  induction xs with
  | nil => simp [clsE]
  | cons e xs ih =>
    obtain ⟨a, b⟩ := e
    simp only [map_keys, List.pairwise_cons] at hp
    rw [clsE_cons]
    split
    · next hκ =>
      suffices hn : clsE κ xs = [] by simp [hn]
      refine List.filter_eq_nil_iff.mpr fun x hx hκ' => ?_
      refine hp.1 (entryKey x) ?_ (eqKey_eq_iff.mp (hκ.trans (by simpa using hκ' : eqKey (entryKey x) = κ).symm))
      clear ih hp
      induction xs with
      | nil => cases hx
      | cons e xs ih =>
        obtain ⟨c, w⟩ := e
        rcases List.mem_cons.mp hx with rfl | hx
        · exact .head _
        · exact .tail _ (ih hx)
    · exact ih hp.2

/-- `distinct_fo` generalized to `FoKeysInf` (including infinite ADTs such as `List`). -/
theorem distinct_fo_keysInf (hO : O.SoundRest) {n : Int} {T : Ty} (hF : FoTy P T)
    (hFk : FoKeysInf P T) :
    ∀ {xs : List Value}, (∀ x ∈ xs, valTy (pCs P) (pSs P) T x = true) →
      distinct_values O P n xs = .Ok true → xs.Pairwise fun a b => canonD a ≠ canonD b
  | [], _, _ => .nil
  | x :: xs, h, hd => by
    classical
    have hx := h x (.head _)
    have hs := set_contains_c hO (n := n) fun y hy =>
      value_eq_canonD_keysInf hO hF hFk (h y (.tail _ hy)) hx
    simp only [distinct_values, without_functions_eq fun y hy => fo_no_closure hF (h y (.tail _ hy)),
      fo_no_closure hF hx, hs, Bool.false_eq_true, dite_false] at hd
    by_cases hm : ∃ y ∈ xs, canonD y = canonD x
    · simp [hm] at hd
    · simp only [hm, decide_false] at hd
      exact .cons (fun y hy he => hm ⟨y, hy, he.symm⟩)
        (distinct_fo_keysInf hO hF hFk (fun y hy => h y (.tail _ hy)) (by simpa using hd))

/-- `cls_of_distinct` generalized to `FoKeysInf` (including infinite ADTs such as `List`). -/
theorem cls_of_distinct_keysInf (hO : O.SoundRest) (hK : FoTy P K) (hKk : FoKeysInf P K)
    {xs : List MapEntry}
    (hx : ∀ x ∈ xs, valTy (pCs P) (pSs P) K (entryKey x) = true) {n : Int}
    (h : distinct_values O P n (map_keys xs) = .Ok true) (κ : Int) : (clsE κ xs).length ≤ 1 := by
  have hk : ∀ {xs : List MapEntry} {k}, k ∈ map_keys xs → ∃ x ∈ xs, entryKey x = k := by
    intro xs
    induction xs with
    | nil => intro k h; cases h
    | cons e xs ih =>
      obtain ⟨a, b⟩ := e
      intro k h
      rcases List.mem_cons.mp h with rfl | h
      · exact ⟨_, .head _, rfl⟩
      · obtain ⟨x, hx, he⟩ := ih h; exact ⟨x, .tail _ hx, he⟩
  have hp := distinct_fo_keysInf hO hK hKk
    (fun k hm => by obtain ⟨x, hm', rfl⟩ := hk hm; exact hx x hm') h
  clear h hx
  induction xs with
  | nil => simp [clsE]
  | cons e xs ih =>
    obtain ⟨a, b⟩ := e
    simp only [map_keys, List.pairwise_cons] at hp
    rw [clsE_cons]
    split
    · next hκ =>
      suffices hn : clsE κ xs = [] by simp [hn]
      refine List.filter_eq_nil_iff.mpr fun x hx hκ' => ?_
      refine hp.1 (entryKey x) ?_ (eqKey_eq_iff.mp
        (hκ.trans (by simpa using hκ' : eqKey (entryKey x) = κ).symm))
      clear ih hp
      induction xs with
      | nil => cases hx
      | cons e xs ih =>
        obtain ⟨c, w⟩ := e
        rcases List.mem_cons.mp hx with rfl | hx
        · exact .head _
        · exact .tail _ (ih hx)
    · exact ih hp.2

end Inox.Joined
