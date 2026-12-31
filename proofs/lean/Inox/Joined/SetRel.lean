module

public import Inox.Joined.CompTy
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
# Operations on sets matched in any order

`SetRel` matches each element of a set with one of the other: related to it, or without closures
and the same up to the equality. It is what the typed relation says of two sets whose elements are
of a type of `CmpTy` (`tr_setRel`, `setRel_tr`), whatever the order of the elements. Insertion and
union keep such sets matched. Where their elements hold no functions, membership and inclusion give
the same results on them, and intersection and difference keep them matched.
-/

namespace Inox.Joined

open Inox.Semantics Inox.Bridge Inox.Classes
open Classical

section
variable {Ws : Oracle → Prop} {O : Oracle} {P : Program} {l : Leaf}

/-- Values of the type `T` that are related, or the same up to the equality and without closures. -/
def ERel (Ws : Oracle → Prop) (P : Program) (l : Leaf) (T : Ty) (x y : Value) : Prop :=
  valTy (pCs P) (pSs P) T x = true ∧ valTy (pCs P) (pSs P) T y = true ∧ (TRq Ws P l T x y ∨ CE x y)

/-- Each element of a set is matched with one of the other. -/
def SetRel (Ws : Oracle → Prop) (P : Program) (l : Leaf) (T : Ty) (xs ys : List Value) : Prop :=
  (∀ x ∈ xs, ∃ y ∈ ys, ERel Ws P l T x y) ∧ ∀ y ∈ ys, ∃ x ∈ xs, ERel Ws P l T x y

theorem erel_of_tr {T : Ty} {x y : Value} (h : TRq Ws P l T x y) : ERel Ws P l T x y :=
  ⟨tr_valTy h, tr_valTy_r h, .inl h⟩

theorem erel_cf {T : Ty} {x y : Value} (hT : CmpP P T) (h : ERel Ws P l T x y) (hc : cfV x ∨ cfV y) :
    canonD x = canonD y := by
  rcases h.2.2 with h | h
  · exact tr_cf h hT hc
  · exact h.1

theorem erel_contains_function {T : Ty} {x y : Value} (h : ERel Ws P l T x y) :
    contains_function x = contains_function y := by
  rcases h.2.2 with h | h
  · exact tr_contains_function h
  · rw [h.2.1, h.2.2]

theorem setRel_typed {T : Ty} {xs ys : List Value} (h : SetRel Ws P l T xs ys) :
    (∀ x ∈ xs, valTy (pCs P) (pSs P) T x = true) ∧ ∀ y ∈ ys, valTy (pCs P) (pSs P) T y = true :=
  ⟨fun x hx => by obtain ⟨_, _, h⟩ := h.1 x hx; exact h.1,
    fun y hy => by obtain ⟨_, _, h⟩ := h.2 y hy; exact h.2.1⟩

/-- Lists related position by position are matched. -/
theorem tre_setRel : ∀ {l : Leaf} {T : Ty} {xs ys : List Value}, TREq Ws P l T xs ys → SetRel Ws P l T xs ys
  | _, _, _, _, .nil => by simp [SetRel]
  | _, _, _, _, .cons h t => by
    obtain ⟨h1, h2⟩ := tre_setRel t
    constructor
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ⟨_, .head _, erel_of_tr h⟩
      · obtain ⟨y, hy, h⟩ := h1 x hx; exact ⟨y, .tail _ hy, h⟩
    · intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact ⟨_, .head _, erel_of_tr h⟩
      · obtain ⟨x, hx, h⟩ := h2 y hy; exact ⟨x, .tail _ hx, h⟩

theorem tre_zip : ∀ {l : Leaf} {T : Ty} {as bs : List Value}, TREq Ws P l T as bs → ∀ p ∈ as.zip bs, TRq Ws P l T p.1 p.2
  | _, _, _, _, .nil, p, hp => by simp at hp
  | _, _, _, _, .cons h t, p, hp => by
    rw [List.zip_cons_cons] at hp
    rcases List.mem_cons.mp hp with rfl | hp
    · exact h
    · exact tre_zip t p hp

/-- Sets related at a set type are sets of values of the type that are matched. -/
theorem tr_setRel {T : Ty} {u w : Value} (h : TRq Ws P l (.SetType T) u w) :
    ∃ t t' xs ys, u = .SetV t xs ∧ w = .SetV t' ys ∧ SetRel Ws P l T xs ys ∧
      storedOk T t xs = true ∧ storedOk T t' ys = true := by
  cases h with
  | base h => simp [baseV] at h
  | set h hok => exact ⟨_, _, _, _, rfl, rfl, tre_setRel h, hok⟩
  | setS _ hx hy h hm hok =>
    refine ⟨_, _, _, _, rfl, rfl, ⟨fun x hxm => ?_, fun y hym => ?_⟩, hok⟩
    · obtain ⟨y, hym, hp⟩ := hm.1 x hxm
      exact ⟨y, hym, valAll_iff.mp hx x hxm, valAll_iff.mp hy y hym, hp.imp (tre_zip h _) id⟩
    · obtain ⟨x, hxm, hp⟩ := hm.2 y hym
      exact ⟨x, hxm, valAll_iff.mp hx x hxm, valAll_iff.mp hy y hym, hp.imp (tre_zip h _) id⟩
  | perm hT _ ha hb hc =>
    cases u <;> simp only [valTy, baseV, Bool.false_eq_true] at ha
    cases w <;> simp only [valTy, baseV, Bool.false_eq_true] at hb
    simp only [Bool.and_eq_true, valAll_iff] at ha hb
    simp only [foTy] at hT
    obtain ⟨h1, h2⟩ := canonD_set_eq.mp hc
    refine ⟨_, _, _, _, rfl, rfl, ⟨fun x hx => ?_, fun y hy => ?_⟩, ha.2, hb.2⟩
    · obtain ⟨y, hy, h⟩ := h1 x hx
      exact ⟨y, hy, ha.1 x hx, hb.1 y hy, .inr ⟨h.symm, fo_no_closure hT (ha.1 x hx),
        fo_no_closure hT (hb.1 y hy)⟩⟩
    · obtain ⟨x, hx, h⟩ := h2 y hy
      exact ⟨x, hx, ha.1 x hx, hb.1 y hy, .inr ⟨h, fo_no_closure hT (ha.1 x hx),
        fo_no_closure hT (hb.1 y hy)⟩⟩

  | permK hT hKc ha hb hc =>
    cases u <;> simp only [valTy, baseV, Bool.false_eq_true] at ha
    cases w <;> simp only [valTy, baseV, Bool.false_eq_true] at hb
    simp only [Bool.and_eq_true, valAll_iff] at ha hb
    simp only [foTy] at hT
    obtain ⟨h1, h2⟩ := canonK_set_eq.mp hc
    refine ⟨_, _, _, _, rfl, rfl, ⟨fun x hx => ?_, fun y hy => ?_⟩, ha.2, hb.2⟩
    · obtain ⟨y, hy, h⟩ := h1 x hx
      exact ⟨y, hy, ha.1 x hx, hb.1 y hy, .inl (.permK hT (keyTyK_of_keyTy hKc.set) (ha.1 x hx) (hb.1 y hy) h.symm)⟩
    · obtain ⟨x, hx, h⟩ := h2 y hy
      exact ⟨x, hx, ha.1 x hx, hb.1 y hy, .inl (.permK hT (keyTyK_of_keyTy hKc.set) (ha.1 x hx) (hb.1 y hy) h)⟩

/-- Sets of matched elements are related, at the types of `CmpTy`. -/
theorem setRel_tr {T t t' : Ty} {xs ys : List Value} (hT : CmpP P T) (h : SetRel Ws P l T xs ys)
    (hok : storedOk T t xs = true ∧ storedOk T t' ys = true) :
    TRq Ws P l (.SetType T) (.SetV t xs) (.SetV t' ys) := by
  have hty := setRel_typed h
  have key : ∀ zs : List (Value × Value), (∀ p ∈ zs, ERel Ws P l T p.1 p.2) →
      ∃ as bs, TREq Ws P l T as bs ∧ ∀ p ∈ zs, p ∈ as.zip bs ∨ CE p.1 p.2 := by
    intro zs
    induction zs with
    | nil => intro _; exact ⟨[], [], .nil, by simp⟩
    | cons p zs ih =>
      intro hl
      obtain ⟨as, bs, h1, h2⟩ := ih fun q hq => hl q (.tail _ hq)
      rcases (hl p (.head _)).2.2 with hp | hp
      · refine ⟨p.1 :: as, p.2 :: bs, .cons hp h1, fun q hq => ?_⟩
        rw [List.zip_cons_cons]
        rcases List.mem_cons.mp hq with rfl | hq
        · exact .inl (.head _)
        · exact (h2 q hq).imp (.tail _) id
      · refine ⟨as, bs, h1, fun q hq => ?_⟩
        rcases List.mem_cons.mp hq with rfl | hq
        · exact .inr hp
        · exact h2 q hq
  let f : Value → Value × Value := fun x =>
    if hx : ∃ y ∈ ys, ERel Ws P l T x y then (x, choose hx) else (x, x)
  let g : Value → Value × Value := fun y =>
    if hy : ∃ x ∈ xs, ERel Ws P l T x y then (choose hy, y) else (y, y)
  have hf : ∀ x ∈ xs, (f x).1 = x ∧ (f x).2 ∈ ys ∧ ERel Ws P l T (f x).1 (f x).2 := fun x hx => by
    have hh := h.1 x hx
    simp only [f, dite_eq_left hh, true_and]; exact choose_spec hh
  have hg : ∀ y ∈ ys, (g y).2 = y ∧ (g y).1 ∈ xs ∧ ERel Ws P l T (g y).1 (g y).2 := fun y hy => by
    have hh := h.2 y hy
    simp only [g, dite_eq_left hh, true_and]; exact choose_spec hh
  obtain ⟨as, bs, h1, h2⟩ := key (xs.map f ++ ys.map g) (by
    intro p hp
    rcases List.mem_append.mp hp with hp | hp <;> obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hp
    · exact (hf z hz).2.2
    · exact (hg z hz).2.2)
  refine .setS hT (valAll_iff.mpr hty.1) (valAll_iff.mpr hty.2) h1 ⟨fun x hx => ?_, fun y hy => ?_⟩ hok
  · have := h2 (f x) (List.mem_append_left _ (List.mem_map_of_mem hx))
    have he := (hf x hx).1
    refine ⟨(f x).2, (hf x hx).2.1, this.imp (fun h => ?_) (fun h => by rwa [he] at h)⟩
    rwa [show (x, (f x).2) = f x from Prod.ext he.symm rfl]
  · have := h2 (g y) (List.mem_append_right _ (List.mem_map_of_mem hy))
    have he := (hg y hy).1
    refine ⟨(g y).1, (hg y hy).2.1, this.imp (fun h => ?_) (fun h => by rwa [he] at h)⟩
    rwa [show ((g y).1, y) = g y from Prod.ext rfl he.symm]

variable (hO : O.SoundRest) {n : Int}
include hO

/-! ## Comparisons of values without closures -/

/-- Related values of which the first, and so the second, holds no functions. -/
def SR (Ws : Oracle → Prop) (P : Program) (l : Leaf) (T : Ty) (x y : Value) : Prop :=
  TRq Ws P l T x y ∧ contains_function x = false

omit hO in
theorem sr_right {T : Ty} {x y : Value} (h : SR Ws P l T x y) : contains_function y = false :=
  (tr_contains_function h.1).symm.trans h.2

omit hO in
theorem sr_canonD {T : Ty} (hT : CmpP P T) {x y : Value} (h : SR Ws P l T x y) : canonD x = canonD y :=
  tr_cf h.1 hT (.inl (cfV_of_noClo h.2))

/-- The equality gives the same results on related values without closures of a type of `CmpTy`,
which are the same up to it. -/
theorem cmp_hv {T : Ty} (hT : CmpP P T) (s : Nat) : HVr O P (SR Ws P l T) n s := by
  intro a b a' b' _ _ ha hb r hr
  rw [value_eq_cmp hO hT (tr_valTy ha.1) (tr_valTy hb.1) (.inl (cfV_of_noClo ha.2))] at hr
  cases hr
  refine ⟨0, _, rfl, fun m _ => ?_⟩
  dsimp only
  rw [value_eq_cmp hO hT (tr_valTy_r ha.1) (tr_valTy_r hb.1) (.inl (cfV_of_noClo (sr_right ha))),
    sr_canonD hT ha, sr_canonD hT hb]

/-- Membership of a value without closures compares normal forms. -/
theorem contains_cf {T : Ty} (hT : CmpP P T) {xs : List Value} {v : Value}
    (hx : ∀ x ∈ xs, valTy (pCs P) (pSs P) T x = true) (hv : valTy (pCs P) (pSs P) T v = true)
    (hc : contains_function v = false) (m : Int) :
    O.set_contains P m xs v = .Ok (decide (∃ x ∈ xs, canonD x = canonD v)) :=
  set_contains_c hO fun y hy => value_eq_cmp hO hT (hx y hy) hv (.inr (cfV_of_noClo hc))

omit hO in
/-- Matched sets have the same elements without closures. -/
theorem setRel_mem {T : Ty} (hT : CmpP P T) {xs xs' : List Value} {v v' : Value}
    (hx : SetRel Ws P l T xs xs') (hv : ERel Ws P l T v v') (hc : contains_function v = false) :
    (∃ x ∈ xs, canonD x = canonD v) ↔ ∃ x ∈ xs', canonD x = canonD v' := by
  have hcv := cfV_of_noClo hc
  have hvv := erel_cf hT hv (.inl hcv)
  have hcv' := (cfV_of_canonD hvv).mp hcv
  constructor
  · rintro ⟨x, hxm, he⟩
    obtain ⟨y, hy, hxy⟩ := hx.1 x hxm
    exact ⟨y, hy, by rw [← erel_cf hT hxy (.inl ((cfV_of_canonD he).mpr hcv)), he, hvv]⟩
  · rintro ⟨y, hy, he⟩
    obtain ⟨x, hxm, hxy⟩ := hx.2 y hy
    exact ⟨x, hxm, by rw [erel_cf hT hxy (.inr ((cfV_of_canonD he).mpr hcv')), he, hvv]⟩

/-- Membership gives the same results on matched sets and values without closures. -/
theorem contains_setRel {T : Ty} (hT : CmpP P T) {xs xs' : List Value} {v v' : Value}
    (hx : SetRel Ws P l T xs xs') (hv : ERel Ws P l T v v') (hc : contains_function v = false) :
    ER Eq (O.set_contains P n xs v) (fun m => O.set_contains P m xs' v') := by
  intro r hr
  rw [contains_cf hO hT (setRel_typed hx).1 hv.1 hc] at hr
  cases hr
  refine ⟨0, _, rfl, fun m _ => ?_⟩
  dsimp only
  rw [contains_cf hO hT (setRel_typed hx).2 hv.2.1 ((erel_contains_function hv).symm.trans hc)]
  congr 1; rw [decide_eq_decide]
  exact (setRel_mem hT hx hv hc).symm

/-- Inclusion gives the same results on matched sets of values without closures. -/
theorem subset_setRel {T : Ty} (hT : CmpP P T) {xs xs' ys ys' : List Value}
    (hx : SetRel Ws P l T xs xs') (hy : SetRel Ws P l T ys ys')
    (hc : ∀ x ∈ xs, contains_function x = false) :
    ER Eq (O.subset P n xs ys) (fun m => O.subset P m xs' ys') := by
  have hc' : ∀ x ∈ xs', contains_function x = false := fun x hxm =>
    let ⟨y, hym, h⟩ := hx.2 x hxm
    (erel_contains_function h).symm.trans (hc y hym)
  have h1 := fun m x hxm => contains_cf hO hT (setRel_typed hy).1 ((setRel_typed hx).1 x hxm) (hc x hxm) m
  have h2 := fun m x hxm => contains_cf hO hT (setRel_typed hy).2 ((setRel_typed hx).2 x hxm) (hc' x hxm) m
  intro r hr
  rw [subset_of_ok hO fun x hxm => ⟨_, h1 n x hxm⟩] at hr
  cases hr
  refine ⟨0, _, rfl, fun m _ => ?_⟩
  dsimp only
  rw [subset_of_ok hO fun x hxm => ⟨_, h2 m x hxm⟩]
  congr 1; rw [decide_eq_decide]
  constructor
  · intro h x hxm
    obtain ⟨y, hym, hxy⟩ := hx.1 x hxm
    have := h y hym
    rw [h2 m y hym, Result.Ok.injEq, decide_eq_true_eq] at this
    rw [h1 n x hxm, Result.Ok.injEq, decide_eq_true_eq]
    exact (setRel_mem hT hy hxy (hc x hxm)).mpr this
  · intro h x hxm
    obtain ⟨y, hym, hxy⟩ := hx.2 x hxm
    have := h y hym
    rw [h1 n y hym, Result.Ok.injEq, decide_eq_true_eq] at this
    rw [h2 m x hxm, Result.Ok.injEq, decide_eq_true_eq]
    exact (setRel_mem hT hy hxy (hc y hym)).mp this

/-! ## Insertion and union -/

omit hO in
/-- `r` holds the elements `xs` and, of the elements `vs`, each one or, for one without closures,
an element without closures that the equality finds the same. -/
def InsOf (xs vs r : List Value) : Prop :=
  (∀ x ∈ xs, x ∈ r) ∧ (∀ x ∈ r, x ∈ xs ∨ x ∈ vs) ∧
    ∀ v ∈ vs, v ∈ r ∨ contains_function v = false ∧ ∃ x ∈ r, contains_function x = false ∧ canonD x = canonD v

theorem set_insert_cmp {T : Ty} (hT : CmpP P T) {xs : List Value} {v : Value}
    (hx : ∀ x ∈ xs, valTy (pCs P) (pSs P) T x = true) (hv : valTy (pCs P) (pSs P) T v = true) :
    ∃ r, (∀ m, set_insert O P m xs v = .Ok r) ∧ InsOf xs [v] r := by
  by_cases hc : contains_function v = true
  · refine ⟨v :: xs, fun m => by rw [set_insert, dite_eq_left hc], ?_⟩
    simp only [InsOf, List.mem_cons, List.not_mem_nil, or_false, forall_eq]
    exact ⟨fun x h => .inr h, fun x h => h.symm, .inl (.inl trivial)⟩
  · have hc' : contains_function v = false := by simpa using hc
    have hcon : ∀ m, O.set_contains P m (without_functions xs) v =
        .Ok (decide (∃ x ∈ without_functions xs, canonD x = canonD v)) := fun m =>
      set_contains_c hO fun x hxm => value_eq_cmp hO hT (hx x (mem_without_functions.mp hxm).1) hv
        (.inr (cfV_of_noClo hc'))
    by_cases he : ∃ x ∈ without_functions xs, canonD x = canonD v
    · refine ⟨xs, fun m => by
        rw [set_insert, dite_eq_right hc, hcon]; dsimp only; rw [dite_eq_left (decide_eq_true he)], ?_⟩
      obtain ⟨x, hxm, he⟩ := he
      obtain ⟨h1, h2⟩ := mem_without_functions.mp hxm
      simp only [InsOf, List.mem_cons, List.not_mem_nil, or_false, forall_eq]
      exact ⟨fun x h => h, fun x h => .inl h, .inr ⟨hc', x, h1, h2, he⟩⟩
    · refine ⟨v :: xs, fun m => by
        rw [set_insert, dite_eq_right hc, hcon]; dsimp only
        rw [dite_eq_right (by simpa only [decide_eq_true_eq] using he)], ?_⟩
      simp only [InsOf, List.mem_cons, List.not_mem_nil, or_false, forall_eq]
      exact ⟨fun x h => .inr h, fun x h => h.symm, .inl (.inl trivial)⟩

theorem set_insert_all_cmp {T : Ty} (hT : CmpP P T) : ∀ {vs xs : List Value},
    (∀ x ∈ xs, valTy (pCs P) (pSs P) T x = true) → (∀ x ∈ vs, valTy (pCs P) (pSs P) T x = true) →
    ∃ r, (∀ m, set_insert_all O P m xs vs = .Ok r) ∧ InsOf xs vs r
  | [], xs, _, _ => ⟨xs, fun m => by rw [set_insert_all], by simp [InsOf]⟩
  | v :: vs, xs, hx, hv => by
    obtain ⟨r1, h1, i1⟩ := set_insert_cmp hO hT hx (hv v (.head _))
    have hr1 : ∀ x ∈ r1, valTy (pCs P) (pSs P) T x = true := fun x hm => by
      rcases i1.2.1 x hm with h | h
      · exact hx x h
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h; subst h; exact hv _ (.head _)
    obtain ⟨r2, h2, i2⟩ := set_insert_all_cmp hT hr1 fun x hm => hv x (.tail _ hm)
    refine ⟨r2, fun m => by rw [set_insert_all, h1]; exact h2 m, fun x hm => i2.1 x (i1.1 x hm),
      fun x hm => ?_, fun w hw => ?_⟩
    · rcases i2.2.1 x hm with h | h
      · rcases i1.2.1 x h with h | h
        · exact .inl h
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at h; subst h; exact .inr (.head _)
      · exact .inr (.tail _ h)
    · rcases List.mem_cons.mp hw with rfl | hw
      · rcases i1.2.2 _ (.head _) with h | ⟨hc, x, hm, h⟩
        · exact .inl (i2.1 _ h)
        · exact .inr ⟨hc, x, i2.1 x hm, h⟩
      · exact i2.2.2 w hw

omit hO in
theorem insOf_typed {T : Ty} {xs vs r : List Value} (hi : InsOf xs vs r)
    (hx : ∀ x ∈ xs, valTy (pCs P) (pSs P) T x = true) (hv : ∀ x ∈ vs, valTy (pCs P) (pSs P) T x = true) :
    ∀ x ∈ r, valTy (pCs P) (pSs P) T x = true := fun x hm =>
  (hi.2.1 x hm).elim (hx x) (hv x)

omit hO in
/-- Insertions of matched elements into matched sets give matched sets. -/
theorem insOf_setRel {T : Ty} (hT : CmpP P T) {xs xs' vs vs' r r' : List Value}
    (hx : SetRel Ws P l T xs xs') (hv : SetRel Ws P l T vs vs') (h : InsOf xs vs r) (h' : InsOf xs' vs' r') :
    SetRel Ws P l T r r' := by
  have hr := insOf_typed h (setRel_typed hx).1 (setRel_typed hv).1
  have hr' := insOf_typed h' (setRel_typed hx).2 (setRel_typed hv).2
  constructor
  · intro z hz
    rcases h.2.1 z hz with hm | hm
    · obtain ⟨y, hy, hzy⟩ := hx.1 z hm; exact ⟨y, h'.1 y hy, hzy⟩
    · obtain ⟨y, hy, hzy⟩ := hv.1 z hm
      rcases h'.2.2 y hy with hy' | ⟨hc, x, hxm, hxc, hxy⟩
      · exact ⟨y, hy', hzy⟩
      · refine ⟨x, hxm, hr z hz, hr' x hxm, .inr ⟨?_, (erel_contains_function hzy).trans hc, hxc⟩⟩
        rw [hxy]; exact erel_cf hT hzy (.inr (cfV_of_noClo hc))
  · intro z hz
    rcases h'.2.1 z hz with hm | hm
    · obtain ⟨y, hy, hzy⟩ := hx.2 z hm; exact ⟨y, h.1 y hy, hzy⟩
    · obtain ⟨y, hy, hzy⟩ := hv.2 z hm
      rcases h.2.2 y hy with hy' | ⟨hc, x, hxm, hxc, hxy⟩
      · exact ⟨y, hy', hzy⟩
      · refine ⟨x, hxm, hr x hxm, hr' z hz, .inr ⟨?_, hxc, (erel_contains_function hzy).symm.trans hc⟩⟩
        rw [hxy]; exact erel_cf hT hzy (.inl (cfV_of_noClo hc))

/-! ## Intersection and difference -/

/-- Filters of matched sets of values without closures by matched sets give matched sets. -/
theorem filter_setRel {T : Ty} (hT : CmpP P T) (keep : Bool) {xs xs' ys ys' : List Value}
    (hx : SetRel Ws P l T xs xs') (hy : SetRel Ws P l T ys ys')
    (hc : ∀ x ∈ xs, contains_function x = false) :
    ER (SetRel Ws P l T) (set_filter O P n xs ys keep) (fun m => set_filter O P m xs' ys' keep) := by
  have hc' : ∀ x ∈ xs', contains_function x = false := fun x hxm =>
    let ⟨y, hym, h⟩ := hx.2 x hxm
    (erel_contains_function h).symm.trans (hc y hym)
  have h1 := fun m x hxm => contains_cf hO hT (setRel_typed hy).1 ((setRel_typed hx).1 x hxm) (hc x hxm) m
  have h2 := fun m x hxm => contains_cf hO hT (setRel_typed hy).2 ((setRel_typed hx).2 x hxm) (hc' x hxm) m
  intro r hr
  obtain ⟨-, rfl⟩ := set_filter_iff.mp hr
  refine ⟨0, xs'.filter fun x => decide (O.set_contains P 0 ys' x = .Ok keep), ⟨?_, ?_⟩,
    fun m _ => set_filter_iff.mpr ⟨fun x hxm => ⟨_, h2 m x hxm⟩, List.filter_congr fun x hxm => by
      rw [h2 m x hxm, h2 0 x hxm]⟩⟩
  · intro x hxm
    obtain ⟨hxm, hk⟩ := List.mem_filter.mp hxm
    obtain ⟨y, hym, hxy⟩ := hx.1 x hxm
    refine ⟨y, List.mem_filter.mpr ⟨hym, ?_⟩, hxy⟩
    rw [h1 n x hxm] at hk
    rw [h2 0 y hym, ← decide_eq_decide.mpr (setRel_mem hT hy hxy (hc x hxm))]; exact hk
  · intro y hym
    obtain ⟨hym, hk⟩ := List.mem_filter.mp hym
    obtain ⟨x, hxm, hxy⟩ := hx.2 y hym
    refine ⟨x, List.mem_filter.mpr ⟨hxm, ?_⟩, hxy⟩
    rw [h2 0 y hym] at hk
    rw [h1 n x hxm, decide_eq_decide.mpr (setRel_mem hT hy hxy (hc x hxm))]; exact hk

end

end Inox.Joined
