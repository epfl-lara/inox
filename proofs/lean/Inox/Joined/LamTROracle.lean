import Inox.Joined.LamTR

/-!
# The typed relation is structural

Values related by the typed relation form a structural relation indexed by types
(`structural_tr`): scalars are related to themselves, tuples and data values to values of the same
shape with parts related at the types of the parts, collections element by element, and function
values only to function values. A data value of a sort with a custom equality is related only to
itself (`TR.adt`), and the values compared with it at its type are of its sort, so the custom
equality gives related values the same results. The oracle's equality of values, and with it the
operations of sets, bags and maps, thus keeps the typed relation at any type (`tr_hv`), from the
lemmas of `Joined/RelOracle.lean`.
-/

namespace Inox.Joined

open Inox.Semantics Inox.Bridge Inox.Classes

/-- The types of the elements of a tuple type. -/
def tupI : Ty → List Ty
  | .TupleType Ts => Ts
  | _ => []

/-- The type of the elements of a set or bag type. -/
def elI : Ty → Ty
  | .SetType T | .BagType T => T
  | T => T

/-- The type of the keys of a map type. -/
def keyI : Ty → Ty
  | .MapType K _ => K
  | T => T

/-- The type of the values of a map type. -/
def valI : Ty → Ty
  | .MapType _ V => V
  | T => T

/-- The types of the fields of the constructor `c` at a data type. -/
def adtI (P : Program) : Ty → Id → List Ty
  | .ADTType s tps, c => (ctorTys (pCs P) (pSs P) s tps c).getD []
  | _, _ => []

section
variable {O : Oracle} {P : Program}

theorem trl_rli : ∀ {Ts : List Ty} {xs ys : List Value}, TRL O P Ts xs ys → RLi (TR O P) Ts xs ys
  | _, _, _, .nil => .nil
  | _, _, _, .cons h t => .cons h (trl_rli t)

theorem tre_rl : ∀ {T : Ty} {xs ys : List Value}, TRE O P T xs ys → RL (TR O P T) xs ys
  | _, _, _, .nil => .nil
  | _, _, _, .cons h t => .cons h (tre_rl t)
theorem rl_tre : ∀ {T : Ty} {xs ys : List Value}, RL (TR O P T) xs ys → TRE O P T xs ys
  | _, _, _, .nil => .nil
  | _, _, _, .cons h t => .cons h (rl_tre t)
theorem trb_rb : ∀ {T : Ty} {xs ys : List BagEntry}, TRB O P T xs ys → RB (TR O P T) xs ys
  | _, _, _, .nil => .nil
  | _, _, _, .cons h t => .cons h (trb_rb t)
theorem rb_trb : ∀ {T : Ty} {xs ys : List BagEntry}, RB (TR O P T) xs ys → TRB O P T xs ys
  | _, _, _, .nil => .nil
  | _, _, _, .cons h t => .cons h (rb_trb t)
theorem trm_rm : ∀ {K V : Ty} {xs ys : List MapEntry}, TRM O P K V xs ys →
    RM (TR O P K) (TR O P V) xs ys
  | _, _, _, _, .nil => .nil
  | _, _, _, _, .cons h hv t => .cons h hv (trm_rm t)
theorem rm_trm : ∀ {K V : Ty} {xs ys : List MapEntry}, RM (TR O P K) (TR O P V) xs ys →
    TRM O P K V xs ys
  | _, _, _, _, .nil => .nil
  | _, _, _, _, .cons h hv t => .cons h hv (rm_trm t)

theorem rl_mono {R R' : Value → Value → Prop} (hR : ∀ a b, R a b → R' a b) :
    ∀ {xs ys : List Value}, RL R xs ys → RL R' xs ys
  | _, _, .nil => .nil
  | _, _, .cons h t => .cons (hR _ _ h) (rl_mono hR t)
theorem rb_mono {R R' : Value → Value → Prop} (hR : ∀ a b, R a b → R' a b) :
    ∀ {xs ys : List BagEntry}, RB R xs ys → RB R' xs ys
  | _, _, .nil => .nil
  | _, _, .cons h t => .cons (hR _ _ h) (rb_mono hR t)
theorem rm_mono {R R' S S' : Value → Value → Prop} (hR : ∀ a b, R a b → R' a b)
    (hS : ∀ a b, S a b → S' a b) : ∀ {xs ys : List MapEntry}, RM R S xs ys → RM R' S' xs ys
  | _, _, .nil => .nil
  | _, _, .cons h hv t => .cons (hR _ _ h) (hS _ _ hv) (rm_mono hR hS t)

theorem structural_tr : Structural (TR O P) tupI elI keyI valI (adtI P) where
  leaf := fun {i a w} h hl => by
    cases h with
    | base => rfl
    | tuple => simp [leafV] at hl
    | adt => simp [leafV] at hl
    | fo _ _ _ _ _ hf => obtain ⟨_, _, _, rfl⟩ := hf; simp [leafV] at hl
    | _ => simp [leafV] at hl
  tuple := fun {i xs w} h => by
    cases h with
    | base h => simp [baseV] at h
    | tuple h => exact ⟨_, rfl, trl_rli h⟩
    | fo _ _ _ _ _ hf => obtain ⟨_, _, _, hf⟩ := hf; cases hf
  set := fun {i t xs w} h => by
    cases h with
    | base h => simp [baseV] at h
    | set h => exact ⟨_, rfl, tre_rl h⟩
    | fo _ _ _ _ _ hf => obtain ⟨_, _, _, hf⟩ := hf; cases hf
  bag := fun {i t xs w} h => by
    cases h with
    | base h => simp [baseV] at h
    | bag h => exact ⟨_, rfl, trb_rb h⟩
    | fo _ _ _ _ _ hf => obtain ⟨_, _, _, hf⟩ := hf; cases hf
  map := fun {i k t xs d w} h => by
    cases h with
    | base h => simp [baseV] at h
    | map h hd => exact ⟨_, _, rfl, trm_rm h, hd⟩
    | fo _ _ _ _ _ hf => obtain ⟨_, _, _, hf⟩ := hf; cases hf
  adt := fun {i c tps xs w} h => by
    cases h with
    | base h => simp [baseV] at h
    | adt hF h _ => exact ⟨_, rfl, by simp only [adtI, hF, Option.getD_some]; exact trl_rli h⟩
    | fo _ _ _ _ _ hf => obtain ⟨_, _, _, hf⟩ := hf; cases hf

/-- A constructor with a custom equality belongs to a sort with a custom equality. -/
theorem sortEq_of_ctorTys {s : Id} {tps : List Ty} {c f : Id} {Fs : List Ty}
    (hF : ctorTys (pCs P) (pSs P) s tps c = some Fs) (hf : sort_equality P c = some f) :
    sortEq (pSs P) s = true := by
  cases P with
  | Program fs cs ss is eqs x =>
    simp only [pCs, pSs] at hF ⊢
    simp only [sort_equality] at hf
    match hk : lookup_ctor cs c, hsr : lookup_sort ss s with
    | .Ok (.Constructor c' s' fl), .Ok (.Sort nm tparams inv eqf) =>
      simp only [ctorTys, hk, hsr] at hF
      split at hF
      · rename_i hss
        simp only [beq_iff_eq] at hss
        simp only [hk, hss, hsr] at hf
        simp [sortEq, hsr, hf]
      · cases hF
    | .Ok (.Constructor ..), .Stuck | .Ok (.Constructor ..), .OutOfFuel
    | .Stuck, _ | .OutOfFuel, _ => simp [ctorTys, hk, hsr] at hF

/-- At a data type whose sort has a custom equality, values are related only to themselves. -/
theorem tr_eq_sortEq {s : Id} {tps : List Ty} {a b : Value} (h : TR O P (.ADTType s tps) a b)
    (hs : sortEq (pSs P) s = true) : b = a := by
  cases h with
  | base h => simp [baseV] at h
  | adt _ _ heq => rw [heq hs]

mutual
theorem tr_has_closure : ∀ {T : Ty} {a b : Value}, TR O P T a b → has_closure a = has_closure b
  | _, _, _, .base _ => rfl
  | _, _, _, .tuple h => by simp only [has_closure]; exact trl_has_closure h
  | _, _, _, .adt _ h _ => by simp only [has_closure]; exact trl_has_closure h
  | _, _, _, .fo _ _ _ _ _ hf hg => by
    obtain ⟨_, _, _, rfl⟩ := hf; obtain ⟨_, _, _, rfl⟩ := hg; rfl
  | _, _, _, .clo .. => rfl
  | _, _, _, .prop .. => rfl
  | _, _, _, .set _ | _, _, _, .bag _ | _, _, _, .map _ _ => rfl

theorem trl_has_closure : ∀ {Ts : List Ty} {xs ys : List Value}, TRL O P Ts xs ys →
    any_has_closure xs = any_has_closure ys
  | _, _, _, .nil => rfl
  | _, _, _, .cons h t => by
    simp only [any_has_closure]; rw [tr_has_closure h, trl_has_closure t]
end

variable (hO : O.Sound) {n : Int}
include hO

/-- The equality of values, and with it the operations of collections, keep the typed relation
at any type. -/
theorem tr_hv (T : Ty) : ∀ s, HVr O P (TR O P T) n s := fun s =>
  rr_value_eq_s hO structural_tr (fun i f c tps xs d tps2 ys a' b' hf ha hb v hv => by
    cases ha with
    | base h => simp [baseV] at h
    | fo _ _ _ _ _ hg => obtain ⟨_, _, _, hg⟩ := hg; cases hg
    | adt hF _ heq =>
      have hs := sortEq_of_ctorTys hF hf
      rw [heq hs, tr_eq_sortEq hb hs]
      exact ⟨n, fun m hm => (call_mono_all hO hm _ _ _ _).ok hv⟩) s T

theorem tr_hc (T : Ty) : ∀ a b, TR O P T a b → has_closure a = has_closure b :=
  fun _ _ h => tr_has_closure h

end

/-! ## Collections of the typed relation -/

section
variable {O : Oracle} {P : Program}

theorem tr_set_elems {T : Ty} {s s' : Value} (h : TR O P (.SetType T) s s') :
    RL (TR O P T) (set_elems s) (set_elems s') := by
  cases h with
  | base h => simp [baseV] at h
  | set h => exact tre_rl h

theorem tr_set_with {T : Ty} {s s' : Value} {xs ys : List Value} (h : TR O P (.SetType T) s s')
    (hx : RL (TR O P T) xs ys) : TR O P (.SetType T) (set_with s xs) (set_with s' ys) := by
  cases h with
  | base h => simp [baseV] at h
  | set _ => exact .set (rl_tre hx)

theorem tr_bag_entries {T : Ty} {s s' : Value} (h : TR O P (.BagType T) s s') :
    RB (TR O P T) (bag_entries s) (bag_entries s') := by
  cases h with
  | base h => simp [baseV] at h
  | bag h => exact trb_rb h

theorem tr_bag_with {T : Ty} {s s' : Value} {xs ys : List BagEntry} (h : TR O P (.BagType T) s s')
    (hx : RB (TR O P T) xs ys) : TR O P (.BagType T) (bag_with s xs) (bag_with s' ys) := by
  cases h with
  | base h => simp [baseV] at h
  | bag _ => exact .bag (rb_trb hx)

/-- Maps related at a map type have related entries and defaults. -/
theorem tr_map_inv {K V : Ty} {m m' : Value} (h : TR O P (.MapType K V) m m') :
    ∃ k t xs ys d d', m = .MapV k t xs d ∧ m' = .MapV k t ys d' ∧
      RM (TR O P K) (TR O P V) xs ys ∧ TR O P V d d' := by
  cases h with
  | base h => simp [baseV] at h
  | map h hd => exact ⟨_, _, _, _, _, _, rfl, rfl, trm_rm h, hd⟩

variable {n : Int} {e1 e2 : Env}

theorem er_tset {a : Expr} {T : Ty}
    (h : ER (TR O P (.SetType T)) (eval O P true n e1 a) (fun m => eval O P true m e2 a)) :
    ER (TR O P (.SetType T)) (eval_set O P true n e1 a) (fun m => eval_set O P true m e2 a) := by
  intro v hv
  rw [eval_set] at hv
  split at hv
  · rename_i w hw
    obtain ⟨N, w', hww, hN⟩ := h w hw
    split at hv
    · cases hv
      cases hww with
      | base h => simp [baseV] at h
      | set h' => exact ⟨N, _, .set h', fun m hm => by dsimp only at hN ⊢; rw [eval_set, hN m hm]⟩
    · cases hv
  all_goals cases hv

theorem er_tbag {a : Expr} {T : Ty}
    (h : ER (TR O P (.BagType T)) (eval O P true n e1 a) (fun m => eval O P true m e2 a)) :
    ER (TR O P (.BagType T)) (eval_bag O P true n e1 a) (fun m => eval_bag O P true m e2 a) := by
  intro v hv
  rw [eval_bag] at hv
  split at hv
  · rename_i w hw
    obtain ⟨N, w', hww, hN⟩ := h w hw
    split at hv
    · cases hv
      cases hww with
      | base h => simp [baseV] at h
      | bag h' => exact ⟨N, _, .bag h', fun m hm => by dsimp only at hN ⊢; rw [eval_bag, hN m hm]⟩
    · cases hv
  all_goals cases hv

end

end Inox.Joined
