module

public import Inox.Joined.CollLow
public import Inox.PrimsDistinct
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
# Sets and maps of one class

Sets whose elements are matched, each with one of the other of the same class, are of one class
(`csame_set`), whatever functions the elements contain and in whatever order the sets list them.
So are maps of first-order keys that map each class of keys to values of one class (`csame_map`).
-/

namespace Inox.Joined

open Inox.Semantics Inox.Bridge Logos
open Inox.Equivalent (EV EVs)

variable {Ws : Oracle → Prop} {O : Oracle} {P : Program} {br : ByResults} {l : Leaf} {T : Ty}

/-- The elements `xs`, with one of the occurrences of each that equality compares as values. -/
noncomputable def dedupPrims : List Value → List Value
  | [] => []
  | x :: xs => if eq_prim x && mem_value x xs then dedupPrims xs else x :: dedupPrims xs

theorem mem_dedupPrims {a : Value} : ∀ {xs : List Value}, a ∈ dedupPrims xs ↔ a ∈ xs
  | [] => Iff.rfl
  | x :: xs => by
    rw [dedupPrims]
    split
    · next h =>
      simp only [Bool.and_eq_true, mem_value_iff] at h
      rw [mem_dedupPrims, List.mem_cons]
      exact ⟨.inr, fun hm => hm.elim (fun e => e ▸ h.2) id⟩
    · rw [List.mem_cons, List.mem_cons, mem_dedupPrims]

theorem dedupPrims_distinct : ∀ xs : List Value, prims_distinct (dedupPrims xs) = true
  | [] => by simp [dedupPrims, prims_distinct]
  | x :: xs => by
    rw [dedupPrims]
    split
    · exact dedupPrims_distinct xs
    · next h =>
      simp only [Bool.and_eq_true, mem_value_iff, not_and] at h
      exact prims_distinct_cons (fun hp hm => h hp (mem_dedupPrims.mp hm)) (dedupPrims_distinct xs)

theorem storedOk_dedup (xs : List Value) : storedOk T T (dedupPrims xs) = true := by
  simp [storedOk, dedupPrims_distinct]

theorem tre_of_all {xs : List Value} (h : ∀ x ∈ xs, TRq Ws P l T x x) : TREq Ws P l T xs xs := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih => exact .cons (h x (by simp)) (ih fun y hy => h y (by simp [hy]))

theorem mem_zip_self {x : Value} : ∀ {xs : List Value}, x ∈ xs → (x, x) ∈ xs.zip xs
  | y :: ys, h => by
    rcases List.mem_cons.mp h with rfl | h
    · simp
    · exact List.mem_cons_of_mem _ (mem_zip_self h)

/-- Sets of the same elements are related. -/
theorem tr_set_mem (hT : CmpTy (pCs P) (pSs P) T) {t t' : Ty} {xs ys : List Value}
    (hx : ∀ x ∈ xs, TRq Ws P l T x x) (h : ∀ x, x ∈ xs ↔ x ∈ ys) (h1 : storedOk T t xs = true)
    (h2 : storedOk T t' ys = true) : TRq Ws P l (.SetType T) (.SetV t xs) (.SetV t' ys) :=
  .setS hT (valAll_iff.mpr fun x hm => tr_valTy (hx x hm))
    (valAll_iff.mpr fun y hm => tr_valTy (hx y ((h y).mpr hm))) (tre_of_all hx)
    ⟨fun x hm => ⟨x, (h x).mp hm, .inl (mem_zip_self hm)⟩,
      fun y hm => ⟨y, (h y).mpr hm, .inl (mem_zip_self ((h y).mpr hm))⟩⟩ ⟨h1, h2⟩

/-- Values of a first-order type of `Both` are related both ways. -/
theorem Both.fo (hm : Ws O) {a b : Value} (hT : ByResults.on → FoTy P T) :
    Both Ws P T a b → ∃ l : Leaf, LeafOks Ws P l ∧ TRq Ws P l T a b ∧ TRq Ws P l T b a
  | .tr l hl h h' => ⟨l, hl, h, h'⟩
  | .per on h =>
    have ⟨h1, h2, h3⟩ := perT_fo _ _ _ (hT on) (h O hm)
    ⟨none, leafOks_none, .perm (hT on) h1 h2 h3, .perm (hT on) h2 h1 h3.symm⟩

/-- Sets of values of a class, whose elements are first-order where the classes go by results. -/
theorem selfT_set (hfo : ByResults.on → FoTy P T) {t : Ty} {xs : List Value}
    (h : ∀ x ∈ xs, SelfT O P T x) (hs : storedOk T t xs = true) :
    SelfT O P (.SetType T) (.SetV t xs) := fun W hW =>
  have ht : TCV W P (.SetType T) (.SetV t xs) := .set (tcve_iff.2 fun x hm => (h x hm W hW).1) hs
  ⟨ht, fun on => perT_self_fo (by simpa only [FoTy, foTy] using hfo on) ht⟩

theorem cstep_set_mem (hT : CmpTy (pCs P) (pSs P) T) (hfo : ByResults.on → FoTy P T) {t t' : Ty} {xs ys : List Value}
    (hx : ∀ x ∈ xs, SelfT O P T x) (h : ∀ x, x ∈ xs ↔ x ∈ ys) (h1 : storedOk T t xs = true)
    (h2 : storedOk T t' ys = true) : CStep O P (.SetType T) (.SetV t xs) (.SetV t' ys) :=
  have hy := fun y hm => hx y ((h y).mpr hm)
  ⟨selfT_set hfo hx h1, selfT_set hfo hy h2,
    .inl (.tr none leafOks_none (tr_set_mem hT (fun x hm => tcv_tr (hx x hm O world_self).1) h h1 h2)
      (tr_set_mem hT (fun x hm => tcv_tr (hy x hm O world_self).1) (fun x => (h x).symm) h2 h1))⟩

/-- One element of a set replaced by one related to it. -/
theorem tr_set_head (hT : CmpTy (pCs P) (pSs P) T) {a b : Value} {xs : List Value}
    (hx : ∀ x ∈ xs, TRq Ws P l T x x) (ha : TRq Ws P l T a a) (hb : TRq Ws P l T b b) (h : TRq Ws P l T a b) :
    TRq Ws P l (.SetType T) (.SetV T (dedupPrims (a :: xs))) (.SetV T (dedupPrims (b :: xs))) := by
  have hv : ∀ {c}, TRq Ws P l T c c → valAll (pCs P) (pSs P) T (dedupPrims (c :: xs)) = true :=
    fun hc => valAll_iff.mpr fun x hm => by
      rcases List.mem_cons.mp (mem_dedupPrims.mp hm) with rfl | hm
      · exact tr_valTy hc
      · exact tr_valTy (hx x hm)
  refine .setS hT (hv ha) (hv hb) (.cons h (tre_of_all hx)) ⟨fun x hm => ?_, fun y hm => ?_⟩
    ⟨storedOk_dedup _, storedOk_dedup _⟩
  · rcases List.mem_cons.mp (mem_dedupPrims.mp hm) with rfl | hm
    · exact ⟨b, mem_dedupPrims.mpr (by simp), .inl (by simp)⟩
    · exact ⟨x, mem_dedupPrims.mpr (by simp [hm]), .inl (by simp [mem_zip_self hm])⟩
  · rcases List.mem_cons.mp (mem_dedupPrims.mp hm) with rfl | hm
    · exact ⟨a, mem_dedupPrims.mpr (by simp), .inl (by simp)⟩
    · exact ⟨y, mem_dedupPrims.mpr (by simp [hm]), .inl (by simp [mem_zip_self hm])⟩

theorem evs_refl : ∀ xs : List Value, EVs xs xs
  | [] => by simp [EVs]
  | x :: xs => by
    have h := evs_refl xs
    simp only [EVs, equiv_values, Bool.and_eq_true] at h ⊢
    exact ⟨Inox.Equivalent.eqv_refl x, h⟩

/-- Equivalent values that equality compares as values are the same. -/
theorem inv_prim : ∀ {a b : Value}, Inox.Equivalent.Inv a b →
    eq_prim a = eq_prim b ∧ (eq_prim a = true → a = b)
  | .ClosureV _ _ (.Env _ _), b, h | .PropV _ (.Env _ _), b, h => by
    revert h; cases b <;> simp [Inox.Equivalent.Inv, eq_prim]
  | .SetV _ _, b, h | .BagV _ _, b, h | .MapV _ _ _ _, b, h | .ADTV _ _ _, b, h | .TupleV _, b, h => by
    revert h; cases b <;> simp [Inox.Equivalent.Inv, eq_prim]
  | .IntV _, b, h | .BoolV _, b, h | .UnitV, b, h | .CharV _, b, h | .RealV _ _, b, h
  | .StringV _, b, h | .BVV _ _ _, b, h | .FPV _ _ _, b, h | .RoundingModeV _, b, h
  | .GenericV _ _, b, h => by
    simp only [Inox.Equivalent.Inv] at h; subst h; simp

theorem cstep_set_head (hT : CmpTy (pCs P) (pSs P) T) (hfo : ByResults.on → FoTy P T) {a b : Value} {xs : List Value}
    (hx : ∀ x ∈ xs, SelfT O P T x) (h : CStep O P T a b) :
    CStep O P (.SetType T) (.SetV T (dedupPrims (a :: xs))) (.SetV T (dedupPrims (b :: xs))) := by
  obtain ⟨ha, hb, h⟩ := h
  have hs : ∀ {c}, SelfT O P T c → SelfT O P (.SetType T) (.SetV T (dedupPrims (c :: xs))) :=
    fun hc => selfT_set hfo (fun x hm => by
      rcases List.mem_cons.mp (mem_dedupPrims.mp hm) with rfl | hm
      · exact hc
      · exact hx x hm) (storedOk_dedup _)
  refine ⟨hs ha, hs hb, ?_⟩
  rcases h with h | h
  · obtain ⟨l, hl, h1, h2⟩ := h.fo world_self hfo
    have := hl.syn world_self
    have hx := fun x hm => tcv_tr (l := l) (Ws := World O P) (hx x hm O world_self).1
    have ha := tcv_tr (l := l) (Ws := World O P) (ha O world_self).1
    have hb := tcv_tr (l := l) (Ws := World O P) (hb O world_self).1
    exact .inl (.tr l hl (tr_set_head hT hx ha hb h1) (tr_set_head hT hx hb ha h2))
  · refine .inr (Inox.Equivalent.ev_set ?_)
    have hp : eq_prim a = eq_prim b ∧ (eq_prim a = true → a = b) :=
      inv_prim ((Inox.Equivalent.eqv_iff a b).mp h)
    rw [dedupPrims, dedupPrims, ← hp.1]
    cases he : eq_prim a with
    | true => cases hp.2 he; split <;> exact evs_refl _
    | false =>
      simp only [Bool.false_and, Bool.false_eq_true, ite_false]
      have h0 := evs_refl (dedupPrims xs)
      simp only [EVs, equiv_values, Bool.and_eq_true] at h0 ⊢
      exact ⟨h, h0⟩

/-- Sets of pairwise elements of one class. -/
theorem csame_set_pairs (hT : CmpTy (pCs P) (pSs P) T) (hfo : ByResults.on → FoTy P T) : ∀ (ps : List (Value × Value))
    (acc : List Value), (∀ p ∈ ps, CSame O P T p.1 p.2) → (∀ x ∈ acc, SelfT O P T x) →
      CSame O P (.SetType T) (.SetV T (dedupPrims (ps.map (·.1) ++ acc)))
        (.SetV T (dedupPrims (ps.map (·.2) ++ acc)))
  | [], acc, _, ha => .step (cstep_set_mem hT hfo (fun x hm => ha x (by simpa using mem_dedupPrims.mp hm))
      (fun _ => Iff.rfl) (storedOk_dedup _) (storedOk_dedup _))
  | (a, b) :: ps, acc, hp, ha => by
    have hab := hp (a, b) (by simp)
    have hr : ∀ p ∈ ps, CSame O P T p.1 p.2 := fun p hm => hp p (by simp [hm])
    have h1 : ∀ x ∈ ps.map (·.1) ++ acc, SelfT O P T x := fun x hm => by
      rcases List.mem_append.mp hm with hm | hm
      · obtain ⟨p, hq, rfl⟩ := List.mem_map.mp hm; exact (csame_self (hr p hq)).1
      · exact ha x hm
    have hb : ∀ x ∈ b :: acc, SelfT O P T x := fun x hm => by
      rcases List.mem_cons.mp hm with rfl | hm
      · exact (csame_self hab).2
      · exact ha x hm
    have h2 : ∀ x ∈ b :: (ps.map (·.2) ++ acc), SelfT O P T x := fun x hm => by
      rcases List.mem_cons.mp hm with rfl | hm
      · exact (csame_self hab).2
      rcases List.mem_append.mp hm with hm | hm
      · obtain ⟨p, hq, rfl⟩ := List.mem_map.mp hm; exact (csame_self (hr p hq)).2
      · exact ha x hm
    have ih := csame_set_pairs hT hfo ps (b :: acc) hr hb
    refine .trans (gen_map (fun x => Value.SetV T (dedupPrims (x :: (ps.map (·.1) ++ acc))))
      (fun _ _ h => cstep_set_head hT hfo h1 h) hab) (.trans (.step (cstep_set_mem hT hfo (fun x hm => ?_)
        (fun x => ?_) (storedOk_dedup _) (storedOk_dedup _))) (.trans ih (.step (cstep_set_mem hT hfo
          (fun x hm => ?_) (fun x => ?_) (storedOk_dedup _) (storedOk_dedup _)))))
    · rcases List.mem_cons.mp (mem_dedupPrims.mp hm) with rfl | hm
      · exact (csame_self hab).2
      · exact h1 x hm
    · simp only [mem_dedupPrims, List.mem_cons, List.mem_append]; tauto
    · refine h2 x ?_
      simp only [mem_dedupPrims, List.mem_cons, List.mem_append] at hm ⊢; tauto
    · simp only [mem_dedupPrims, List.map_cons, List.cons_append, List.mem_cons, List.mem_append]
      tauto

/-- Sets whose elements are matched, each with one of the other of the same class, are of one
class. -/
theorem csame_set (hT : CmpTy (pCs P) (pSs P) T) (hfo : ByResults.on → FoTy P T) {t t' : Ty} {xs ys : List Value}
    (h1 : ∀ x ∈ xs, ∃ y ∈ ys, CSame O P T x y) (h2 : ∀ y ∈ ys, ∃ x ∈ xs, CSame O P T x y)
    (hx : storedOk T t xs = true) (hy : storedOk T t' ys = true) :
    CSame O P (.SetType T) (.SetV t xs) (.SetV t' ys) := by
  classical
  -- the pairs of elements of one class
  let ps := (xs.flatMap fun x => ys.map fun y => (x, y)).filter fun p => CSame O P T p.1 p.2
  have hp : ∀ {x y}, (x, y) ∈ ps ↔ (x ∈ xs ∧ y ∈ ys) ∧ CSame O P T x y := by
    intro x y; simp [ps]
  have m1 : ∀ x, x ∈ xs ↔ x ∈ dedupPrims (ps.map (·.1) ++ []) := fun x => by
    simp only [mem_dedupPrims, List.append_nil, List.mem_map, Prod.exists, exists_and_right,
      exists_eq_right, hp]
    exact ⟨fun hm => let ⟨y, hy, h⟩ := h1 x hm; ⟨y, ⟨hm, hy⟩, h⟩, fun ⟨_, h, _⟩ => h.1⟩
  have m2 : ∀ y, y ∈ dedupPrims (ps.map (·.2) ++ []) ↔ y ∈ ys := fun y => by
    simp only [mem_dedupPrims, List.append_nil, List.mem_map, Prod.exists, exists_eq_right, hp]
    exact ⟨fun ⟨_, h, _⟩ => h.2, fun hm => let ⟨x, hx, h⟩ := h2 y hm; ⟨x, ⟨hx, hm⟩, h⟩⟩
  have r1 : ∀ x ∈ xs, SelfT O P T x := fun x hm => let ⟨_, _, h⟩ := h1 x hm; (csame_self h).1
  have r2 : ∀ y ∈ ys, SelfT O P T y := fun y hm => let ⟨_, _, h⟩ := h2 y hm; (csame_self h).2
  exact .trans (.step (cstep_set_mem hT hfo r1 m1 hx (storedOk_dedup _)))
    (.trans (csame_set_pairs hT hfo ps [] (fun p hm => (hp.mp hm).2) (by simp))
      (.step (cstep_set_mem hT hfo (fun y hm => r2 y ((m2 y).mp hm)) m2 (storedOk_dedup _) hy)))

/-! ## Maps -/

variable {K V : Ty}

/-- Maps that have each class of first-order keys at most once, and map the classes to related
values, are related. -/
theorem tr_map_lookup (hK : foTy (pSs P) (foSorts (pCs P) (pSs P)) K = true) (hV : CmpP P V)
    {k t k' t' : Ty} {xs ys : List MapEntry} {d d' : Value}
    (ux : ∀ κ, (clsE κ xs).length ≤ 1) (uy : ∀ κ, (clsE κ ys).length ≤ 1)
    (kx : ∀ e ∈ xs, valTy (pCs P) (pSs P) K (entryKey e) = true)
    (ky : ∀ e ∈ ys, valTy (pCs P) (pSs P) K (entryKey e) = true)
    (h : ∀ κ, TRq Ws P l V (lookupK κ xs d) (lookupK κ ys d')) (hd : TRq Ws P l V d d')
    (hok : MapsOk K V k t k' t' xs ys) :
    TRq Ws P l (.MapType K V) (.MapV k t xs d) (.MapV k' t' ys d') := by
  refine .mapS hK (fun κ => ?_) hd hok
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
    exact .same (.cons (.perm hK ha.1 hb.1 (eqKey_eq_iff.mp (ha.2.trans hb.2.symm))) h .nil)
  | _ :: _ :: _, _, h, _ => simp at h
  | _, _ :: _ :: _, _, h => simp at h

/-- The entries of a map of first-order keys that has each class of keys at most once are values of
type-checked closures, where what the map gives each class is. -/
theorem tcvm_of_lookup (hK : foTy (pSs P) (foSorts (pCs P) (pSs P)) K = true) {xs : List MapEntry}
    {d : Value} (ux : ∀ κ, (clsE κ xs).length ≤ 1)
    (kx : ∀ e ∈ xs, valTy (pCs P) (pSs P) K (entryKey e) = true)
    (h : ∀ κ, TCV O P V (lookupK κ xs d)) : TCVM O P K V xs :=
  tcvm_iff.2 fun k w hm => ⟨tcv_of_valTy _ _ _ (Nat.lt_succ_self _) hK (kx _ hm), by
    have hc : MapEntry.MapEntry k w ∈ clsE (eqKey k) xs :=
      List.mem_filter.2 ⟨hm, by simp [entryKey]⟩
    have hv := h (eqKey k)
    have hu := ux (eqKey k)
    unfold lookupK at hv
    generalize clsE (eqKey k) xs = l at hc hu hv
    match l, hu with
    | [], _ => cases hc
    | [e], _ => cases List.mem_singleton.mp hc; exact hv
    | _ :: _ :: _, hu => simp at hu⟩

theorem perL_length {S : FnSpec O P} : ∀ {Ts : List Ty} {xs ys : List Value}, PerL S Ts xs ys →
    xs.length = Ts.length ∧ ys.length = Ts.length
  | [], [], [], _ => ⟨rfl, rfl⟩
  | _ :: _, _ :: _, _ :: _, h => by
    have := perL_length h.2
    simp only [List.length_cons, this, and_self]
  | [], _ :: _, _, h | [], [], _ :: _, h | _ :: _, [], _, h | _ :: _, _ :: _, [], h => by
    simp [PerL] at h

/-- Maps of values of a class: of a type of `perTy` where the classes go by results, and related to
themselves at a type of maps that isn't first-order. -/
theorem selfT_map {v : Value} (h : ∀ W, World O P W → TCV W P (.MapType K V) v)
    (hper : ByResults.on → ∀ W, World O P W →
      foTy (pSs P) (foSorts (pCs P) (pSs P)) (.MapType K V) = false → PerS W P (.MapType K V) v v) :
    SelfT O P (.MapType K V) v := fun W hW =>
  ⟨h W hW, fun on => by
    cases hf : foTy (pSs P) (foSorts (pCs P) (pSs P)) (.MapType K V)
    · exact hper on W hW hf
    · exact perT_self_fo hf (h W hW)⟩

/-- A class of keys of a map that has each class at most once related with itself, where the
value the map gives it is. -/
theorem relC_self_of_lookup {R : Ty → Value → Value → Prop}
    (hK : foTy (pSs P) (foSorts (pCs P) (pSs P)) K = true) {xs : List MapEntry} {d : Value}
    (ux : ∀ κ, (clsE κ xs).length ≤ 1) (kx : ∀ e ∈ xs, valTy (pCs P) (pSs P) K (entryKey e) = true)
    (h : ∀ κ, R V (lookupK κ xs d) (lookupK κ xs d)) (κ : Int) :
    RelC P R K V d d (clsE κ xs) (clsE κ xs) := by
  have h := h κ
  have u := ux κ
  have mx : ∀ e ∈ clsE κ xs, valTy (pCs P) (pSs P) K (entryKey e) = true :=
    fun e he => kx e (List.mem_filter.mp he).1
  unfold lookupK at h
  generalize clsE κ xs = l at h u mx ⊢
  match l, u with
  | [], _ => exact .inl trivial
  | [.MapEntry _ _], _ => exact .inl ⟨⟨hK, mx _ (.head _), mx _ (.head _), rfl⟩, h, trivial⟩
  | _ :: _ :: _, u => simp at u

theorem cstep_map_lookup (hK : foTy (pSs P) (foSorts (pCs P) (pSs P)) K = true) (hV : CmpP P V)
    (hp : ByResults.on → perTy P (.MapType K V) = true)
    {k t k' t' : Ty} {xs ys : List MapEntry} {d : Value}
    (ux : ∀ κ, (clsE κ xs).length ≤ 1) (uy : ∀ κ, (clsE κ ys).length ≤ 1)
    (kx : ∀ e ∈ xs, valTy (pCs P) (pSs P) K (entryKey e) = true)
    (ky : ∀ e ∈ ys, valTy (pCs P) (pSs P) K (entryKey e) = true)
    (h : ∀ κ, SelfT O P V (lookupK κ xs d))
    (he : ∀ κ, lookupK κ ys d = lookupK κ xs d) (hd : SelfT O P V d)
    (hok : MapsOk K V k t k' t' xs ys) :
    CStep O P (.MapType K V) (.MapV k t xs d) (.MapV k' t' ys d) :=
  ⟨selfT_map (fun W hW => .map (tcvm_of_lookup hK ux kx fun κ => (h κ W hW).1) (hd W hW).1
      ⟨hok.1.1, hok.2.1⟩) fun on W hW hf => perT_map_intro hf (hp on) ((hd W hW).2 on)
        ⟨⟨hok.1.1, hok.1.1⟩, hok.2.1, hok.2.1⟩
        (relC_self_of_lookup hK ux kx fun κ => (h κ W hW).2 on),
    selfT_map (fun W hW => .map (tcvm_of_lookup hK uy ky fun κ => by rw [he]; exact (h κ W hW).1)
      (hd W hW).1 ⟨hok.1.2, hok.2.2⟩) fun on W hW hf => perT_map_intro hf (hp on) ((hd W hW).2 on)
        ⟨⟨hok.1.2, hok.1.2⟩, hok.2.2, hok.2.2⟩
        (relC_self_of_lookup hK uy ky fun κ => by rw [he]; exact (h κ W hW).2 on),
    .inl (.tr none leafOks_none
      (tr_map_lookup hK hV ux uy kx ky (fun κ => by rw [he]; exact tcv_tr (h κ O world_self).1)
        (tcv_tr (hd O world_self).1) hok)
      (tr_map_lookup hK hV uy ux ky kx (fun κ => by rw [he]; exact tcv_tr (h κ O world_self).1)
        (tcv_tr (hd O world_self).1) ⟨⟨hok.1.2, hok.1.1⟩, hok.2.2, hok.2.1⟩))⟩

/-- Keys of `l`, one of each of its classes. -/
theorem exists_reps : ∀ l : List Value, ∃ ks : List Value, (∀ k ∈ ks, k ∈ l) ∧
    ks.Pairwise (fun a b => eqKey a ≠ eqKey b) ∧ ∀ k ∈ l, ∃ k' ∈ ks, eqKey k' = eqKey k
  | [] => ⟨[], by simp, .nil, by simp⟩
  | x :: l => by
    obtain ⟨ks, h1, h2, h3⟩ := exists_reps l
    by_cases h : ∃ k ∈ ks, eqKey k = eqKey x
    · exact ⟨ks, fun k hk => .tail _ (h1 k hk), h2, List.forall_mem_cons.mpr ⟨h, h3⟩⟩
    · refine ⟨x :: ks, List.forall_mem_cons.mpr ⟨.head _, fun k hk => .tail _ (h1 k hk)⟩,
        List.pairwise_cons.mpr ⟨fun k hk he => h ⟨k, hk, he.symm⟩, h2⟩,
        List.forall_mem_cons.mpr ⟨⟨x, .head _, rfl⟩, fun k hk => ?_⟩⟩
      obtain ⟨k', hk', he⟩ := h3 k hk
      exact ⟨k', .tail _ hk', he⟩

/-- The map of the keys `ks` to the values `vs`, after the default. -/
def mapOfKeys (K V : Ty) (ks : List Value) : List Value → Value
  | [] => .UnitV
  | d :: vs => .MapV K V (List.zipWith .MapEntry ks vs) d

theorem canonD_mapOfKeys (ks : List Value) {as bs : List Value} (h : canonDs as = canonDs bs) :
    canonD (mapOfKeys K V ks as) = canonD (mapOfKeys K V ks bs) := by
  have key : ∀ (ks : List Value) {as bs : List Value}, canonDs as = canonDs bs →
      canonDE (List.zipWith .MapEntry ks as) = canonDE (List.zipWith .MapEntry ks bs) := by
    intro ks
    induction ks with
    | nil => intros; rfl
    | cons k ks ih =>
      intro as bs h
      cases as <;> cases bs <;> simp only [canonDs, List.cons.injEq, reduceCtorEq] at h
      · rfl
      · simp only [List.zipWith_cons_cons, canonDE, h.1, ih h.2]
  cases as <;> cases bs <;> simp only [canonDs, List.cons.injEq, reduceCtorEq] at h
  · rfl
  · simp only [mapOfKeys, canonD, key ks h.2]
    rw [h.1]

theorem zipWith_map_entry (f : Value → Value) : ∀ ks : List Value,
    List.zipWith MapEntry.MapEntry ks (ks.map f) = ks.map fun k => .MapEntry k (f k)
  | [] => rfl
  | k :: ks => by simp [zipWith_map_entry f ks]

theorem map_keys_zipWith : ∀ {ks vs : List Value}, ks.length = vs.length →
    map_keys (List.zipWith .MapEntry ks vs) = ks
  | [], [], _ => by simp [map_keys]
  | k :: ks, v :: vs, h => by simp [map_keys, map_keys_zipWith (ks := ks) (vs := vs) (by simpa using h)]
  | [], _ :: _, h | _ :: _, [], h => by simp at h

theorem trm_zipWith {ks : List Value} (hk : ∀ k ∈ ks, TRq Ws P l K k k) : ∀ {as bs : List Value},
    TRLq Ws P l (ks.map fun _ => V) as bs →
      TRMq Ws P l K V (List.zipWith .MapEntry ks as) (List.zipWith .MapEntry ks bs) := by
  induction ks with
  | nil => intro as bs _; simp only [List.zipWith_nil_left]; exact .nil
  | cons k ks ih =>
    intro as bs h
    cases h with
    | cons h t => exact .cons (hk k (.head _)) h (ih (fun k hk' => hk k (.tail _ hk')) t)

theorem trl_lengths : ∀ {Ts : List Ty} {as bs : List Value}, TRLq Ws P l Ts as bs →
    as.length = Ts.length ∧ bs.length = Ts.length
  | _, _, _, .nil => ⟨rfl, rfl⟩
  | _, _, _, .cons _ t => by simpa using trl_lengths t

theorem tcvm_zipWith {ks : List Value} (hk : ∀ k ∈ ks, TCV O P K k) : ∀ {as : List Value},
    TCVL O P (ks.map fun _ => V) as → TCVM O P K V (List.zipWith .MapEntry ks as) := by
  induction ks with
  | nil => intro as _; simp only [List.zipWith_nil_left]; exact .nil
  | cons k ks ih =>
    intro as h
    cases h with
    | cons h t => exact .cons (hk k (.head _)) h (ih (fun k hk' => hk k (.tail _ hk')) t)

theorem ev_zipWith : ∀ (ks : List Value) {as bs : List Value}, EVs as bs →
    Inox.Equivalent.EM (List.zipWith .MapEntry ks as) (List.zipWith .MapEntry ks bs)
  | [], _, _, _ => by simp [Inox.Equivalent.EM]
  | _ :: _, [], [], _ => by simp [Inox.Equivalent.EM]
  | _ :: _, [], _ :: _, h | _ :: _, _ :: _, [], h => by simp [EVs] at h
  | k :: ks, a :: as, b :: bs, h => by
    simp only [EVs, equiv_values, Bool.and_eq_true] at h
    have ih := ev_zipWith ks (as := as) (bs := bs) h.2
    simp only [Inox.Equivalent.EM, List.zipWith_cons_cons, equiv_map, Bool.and_eq_true] at ih ⊢
    exact ⟨⟨Inox.Equivalent.eqv_refl k, h.1⟩, ih⟩

theorem clsE_reps {ks : List Value} (f : Value → Value)
    (h : ks.Pairwise (fun a b => eqKey a ≠ eqKey b)) (κ : Int) :
    (clsE κ (ks.map fun k => .MapEntry k (f k))).length ≤ 1 ∧
      ∀ d, lookupK κ (ks.map fun k => .MapEntry k (f k)) d = d ∧ (∀ k ∈ ks, eqKey k ≠ κ) ∨
        ∃ k ∈ ks, eqKey k = κ ∧ lookupK κ (ks.map fun k => .MapEntry k (f k)) d = f k := by
  induction ks with
  | nil => simp [clsE, lookupK]
  | cons k ks ih =>
    obtain ⟨h1, h2⟩ := List.pairwise_cons.mp h
    obtain ⟨i1, i2⟩ := ih h2
    simp only [List.map_cons, clsE_cons, lookupK_cons, entryKey, entryVal]
    by_cases hk : eqKey k = κ
    · have hn : clsE κ (ks.map fun k => MapEntry.MapEntry k (f k)) = [] := by
        simp only [clsE, List.filter_eq_nil_iff, List.mem_map, decide_eq_true_eq]
        rintro _ ⟨k', hk', rfl⟩ he
        exact h1 k' hk' (hk.trans he.symm)
      simp only [hk, hn, ite_true]
      exact ⟨by simp, fun d => .inr ⟨k, .head _, hk, rfl⟩⟩
    · simp only [hk, ite_false]
      refine ⟨i1, fun d => (i2 d).imp (fun h => ⟨h.1, List.forall_mem_cons.mpr ⟨hk, h.2⟩⟩) ?_⟩
      rintro ⟨k', hk', h⟩
      exact ⟨k', .tail _ hk', h⟩

/-- Maps of first-order keys that have each class of keys at most once, and map each class to
values of one class, are of one class, whatever functions the values contain, in whatever order the
maps list their entries, and whichever entries of the value of the default they leave out. -/
theorem csame_map (hK : foTy (pSs P) (foSorts (pCs P) (pSs P)) K = true) (hV : CmpP P V)
    (hp : ByResults.on → perTy P (.MapType K V) = true)
    {k t k' t' : Ty} {xs ys : List MapEntry} {d d' : Value}
    (ux : ∀ κ, (clsE κ xs).length ≤ 1) (uy : ∀ κ, (clsE κ ys).length ≤ 1)
    (kx : ∀ e ∈ xs, valTy (pCs P) (pSs P) K (entryKey e) = true)
    (ky : ∀ e ∈ ys, valTy (pCs P) (pSs P) K (entryKey e) = true)
    (h : ∀ κ, CSame O P V (lookupK κ xs d) (lookupK κ ys d')) (hd : CSame O P V d d')
    (hok : MapsOk K V k t k' t' xs ys) :
    CSame O P (.MapType K V) (.MapV k t xs d) (.MapV k' t' ys d') := by
  obtain ⟨ks, h1, h2, h3⟩ := exists_reps ((xs ++ ys).map entryKey)
  have hkv : ∀ k ∈ ks, valTy (pCs P) (pSs P) K k = true := fun k hk => by
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp (h1 k hk)
    exact (List.mem_append.mp he).elim (kx e) (ky e)
  have hks : storedOk K K ks = true := by
    have : prims_distinct ks = true :=
      (prims_distinct_iff ks).mpr (h2.imp fun hne _ he => hne (by rw [he]))
    simp [storedOk, this]
  -- the map of the keys `ks` that maps them as another does
  have hn : ∀ {k t : Ty} {zs : List MapEntry} {δ : Value}, (∀ κ, (clsE κ zs).length ≤ 1) →
      (∀ e ∈ zs, valTy (pCs P) (pSs P) K (entryKey e) = true) →
      (∀ e ∈ zs, e ∈ xs ++ ys) → (∀ κ, SelfT O P V (lookupK κ zs δ)) →
      SelfT O P V δ → storedOk K k (map_keys zs) = true → erase t = erase V →
      CStep O P (.MapType K V) (.MapV k t zs δ)
        (mapOfKeys K V ks (δ :: ks.map fun k => lookupK (eqKey k) zs δ)) := by
    intro k t zs δ uz kz hz hl hδ hs ht
    have hcl := clsE_reps (fun k => lookupK (eqKey k) zs δ) h2
    simp only [mapOfKeys, zipWith_map_entry]
    refine cstep_map_lookup hK hV hp uz (fun κ => (hcl κ).1) kz (fun e he => ?_) hl (fun κ => ?_) hδ
      ⟨⟨hs, ?_⟩, ht, rfl⟩
    · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp he
      exact hkv k hk
    · rcases (hcl κ).2 δ with ⟨h, hne⟩ | ⟨k, hk, rfl, h⟩
      · rw [h, lookupK_nil]
        refine List.filter_eq_nil_iff.mpr fun e he hκ => ?_
        obtain ⟨k', hk', he'⟩ := h3 (entryKey e) (List.mem_map_of_mem (hz e he))
        exact hne k' hk' (he'.trans (by simpa using hκ))
      · exact h
    · rw [← zipWith_map_entry, map_keys_zipWith (by simp)]; exact hks
  refine .trans (.step (hn ux kx (fun e he => List.mem_append_left _ he)
    (fun κ => (csame_self (h κ)).1) (csame_self hd).1 hok.1.1 hok.2.1)) (.trans ?_
      (.symm (.step (hn uy ky (fun e he => List.mem_append_right _ he)
        (fun κ => (csame_self (h κ)).2) (csame_self hd).2 hok.1.2 hok.2.2))))
  have hr : RelTs (CSame O P) (V :: ks.map fun _ => V)
      (d :: ks.map fun k => lookupK (eqKey k) xs d) (d' :: ks.map fun k => lookupK (eqKey k) ys d') :=
    ⟨hd, by
      clear h1 h2 h3 hkv hks hn
      induction ks with
      | nil => trivial
      | cons k ks ih => exact ⟨h _, ih⟩⟩
  refine gen_map (mapOfKeys K V ks) ?_ (gen_of_relTs world_self hr)
  rintro as bs ⟨h1, h2, h3⟩
  have hs : ∀ {W as}, TCVL W P (V :: ks.map fun _ => V) as →
      TCV W P (.MapType K V) (mapOfKeys K V ks as) := fun h => by
    have l1 := (trl_lengths (tcvl_tr (Ws := World O P) (l := none) h)).1
    cases h with
    | cons h t =>
      refine .map (tcvm_zipWith (fun k hk => tcv_of_valTy _ _ _ (Nat.lt_succ_self _) hK (hkv k hk)) t) h
        ⟨?_, rfl⟩
      rw [map_keys_zipWith (by simpa using l1.symm)]; exact hks
  have ht : ∀ {l as bs}, TRLq (World O P) P l (V :: ks.map fun _ => V) as bs →
      TRq (World O P) P l (.MapType K V) (mapOfKeys K V ks as) (mapOfKeys K V ks bs) := fun h => by
    obtain ⟨l1, l2⟩ := trl_lengths h
    cases h with
    | cons h t =>
      refine .map (trm_zipWith (fun k hk => .perm hK (hkv k hk) (hkv k hk) rfl) t) h
        ⟨?_, ?_, rfl⟩
      · rw [map_keys_zipWith (by simpa using l1.symm)]; exact hks
      · rw [map_keys_zipWith (by simpa using l2.symm)]; exact hks
  have hpm : ∀ {W : Oracle} {cs es : List Value}, ByResults.on →
      foTy (pSs P) (foSorts (pCs P) (pSs P)) (.MapType K V) = false →
      PerL (fnSpec W P) (V :: ks.map fun _ => V) cs es →
      PerS W P (.MapType K V) (mapOfKeys K V ks cs) (mapOfKeys K V ks es) := by
    intro W cs es on hf h
    obtain ⟨l1, l2⟩ := perL_length h
    cases cs <;> cases es <;> simp only [PerL] at h
    simp only [List.length_cons, List.length_map, Nat.add_right_cancel_iff] at l1 l2
    exact perT_map_intro hf (hp on) h.1
      ⟨⟨by rw [map_keys_zipWith l1.symm]; exact hks, by rw [map_keys_zipWith l2.symm]; exact hks⟩,
        rfl, rfl⟩
      fun κ => .inl (relM_cls κ (relM_zipWith (fun k hk => ⟨hK, hkv k hk, hkv k hk, rfl⟩) h.2))
  have s1 := selfT_map (fun W hW => hs (h1 W hW).1) fun on W hW hf => hpm on hf ((h1 W hW).2 on)
  have s2 := selfT_map (fun W hW => hs (h2 W hW).1) fun on W hW hf => hpm on hf ((h2 W hW).2 on)
  have hE : FoTy P V → ∀ {W : Oracle}, PerL (fnSpec W P) (V :: ks.map fun _ => V) as bs →
      canonD (mapOfKeys K V ks as) = canonD (mapOfKeys K V ks bs) := fun hV W h => by
    have hF : ∀ T ∈ V :: ks.map fun _ => V, FoTy P T := by
      simp only [List.mem_cons, List.mem_map]
      rintro T (rfl | ⟨_, _, rfl⟩) <;> exact hV
    exact canonD_mapOfKeys ks (perL_fo hF h)
  refine ⟨s1, s2, h3.imp (fun h => match h with
    | .tr l hl a b => .tr l hl (ht a) (ht b)
    | .per on h => .per on fun W hW => by
        cases hf : foTy (pSs P) (foSorts (pCs P) (pSs P)) (.MapType K V)
        · exact hpm on hf (h W hW)
        · have hV : FoTy P V := by simp only [foTy, Bool.and_eq_true] at hf; exact hf.2
          exact perT_of_fo _ _ _ hf (tcv_valTy (s1 W hW).1) (tcv_valTy (s2 W hW).1) (hE hV (h W hW)))
    fun h => ?_⟩
  cases (h1 O world_self).1 with
  | cons =>
    cases (h2 O world_self).1 with
    | cons =>
      simp only [EVs, equiv_values, Bool.and_eq_true] at h
      exact Inox.Equivalent.ev_map (ev_zipWith ks h.2) h.1

/-- Distinct keys that equality compares as values are of distinct classes. -/
theorem cls_of_prims {xs : List MapEntry} (hp : ∀ e ∈ xs, eq_prim (entryKey e) = true)
    (h : prims_distinct (map_keys xs) = true) (κ : Int) : (clsE κ xs).length ≤ 1 := by
  induction xs with
  | nil => simp [clsE]
  | cons e es ih =>
    obtain ⟨k, v⟩ := e
    have hk := hp _ (.head _)
    simp only [entryKey] at hk
    simp only [map_keys, prims_distinct_iff, List.pairwise_cons] at h
    have ih := ih (fun e he => hp e (.tail _ he)) ((prims_distinct_iff _).mpr h.2)
    rw [clsE_cons]
    split
    · next hκ =>
      suffices hn : clsE κ es = [] by simp [hn]
      refine List.filter_eq_nil_iff.mpr fun e he hκ' => ?_
      have hc : canonD k = canonD (entryKey e) :=
        eqKey_eq_iff.mp (hκ.trans (by simpa using hκ' : eqKey (entryKey e) = κ).symm)
      have hk' := hp e (.tail _ he)
      refine h.1 (entryKey e) (by obtain ⟨k', w⟩ := e; exact mem_keys.mpr ⟨w, he⟩) hk ?_
      revert hc hk hk'
      generalize entryKey e = k'
      cases k <;> cases k' <;> simp [eq_prim, canonD]
    · exact ih

end Inox.Joined
