import Inox.Joined.LamTR

/-!
# The typed relation is structural

Values related by the typed relation at some type (`TRu`) form a structural relation
(`structural_tru`): scalars are related to themselves, tuples and data values to values of the same
shape with related parts, and function values only to function values. A data value of a sort with a
In a program with a custom equality, data values are related only to themselves (`TR.adt`), so
the custom equalities give related values the same results. The oracle's equality of values, and with it the operations of sets, bags and maps, thus
keeps the typed relation at any type (`tr_hv`), from the lemmas of `Joined/RelOracle.lean`.
-/

namespace Inox.Joined

open Inox.Semantics Inox.Bridge Inox.Classes

/-- Values related at some type. -/
def TRu (O : Oracle) (P : Program) (a b : Value) : Prop := ∃ T, TR O P T a b

section
variable {O : Oracle} {P : Program}

theorem trl_rl : ∀ {Ts : List Ty} {xs ys : List Value}, TRL O P Ts xs ys → RL (TRu O P) xs ys
  | _, _, _, .nil => .nil
  | _, _, _, .cons h t => .cons ⟨_, h⟩ (trl_rl t)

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

theorem tru_of {T : Ty} : ∀ a b, TR O P T a b → TRu O P a b := fun _ _ h => ⟨T, h⟩

theorem structural_tru : Structural (TRu O P) where
  leaf := fun {a w} ⟨T, h⟩ hl => by
    cases h with
    | base => rfl
    | tuple => simp [leafV] at hl
    | adt => simp [leafV] at hl
    | fo _ _ _ _ _ hf => obtain ⟨_, _, _, rfl⟩ := hf; simp [leafV] at hl
    | _ => simp [leafV] at hl
  tuple := fun {xs w} ⟨T, h⟩ => by
    cases h with
    | base h => simp [baseV] at h
    | tuple h => exact ⟨_, rfl, trl_rl h⟩
    | fo _ _ _ _ _ hf => obtain ⟨_, _, _, hf⟩ := hf; cases hf
  set := fun {t xs w} ⟨T, h⟩ => by
    cases h with
    | base h => simp [baseV] at h
    | set h => exact ⟨_, rfl, rl_mono tru_of (tre_rl h)⟩
    | fo _ _ _ _ _ hf => obtain ⟨_, _, _, hf⟩ := hf; cases hf
  bag := fun {t xs w} ⟨T, h⟩ => by
    cases h with
    | base h => simp [baseV] at h
    | bag h => exact ⟨_, rfl, rb_mono tru_of (trb_rb h)⟩
    | fo _ _ _ _ _ hf => obtain ⟨_, _, _, hf⟩ := hf; cases hf
  map := fun {k t xs d w} ⟨T, h⟩ => by
    cases h with
    | base h => simp [baseV] at h
    | map h hd => exact ⟨_, _, rfl, rm_mono tru_of tru_of (trm_rm h), ⟨_, hd⟩⟩
    | fo _ _ _ _ _ hf => obtain ⟨_, _, _, hf⟩ := hf; cases hf
  adt := fun {c tps xs w} ⟨T, h⟩ => by
    cases h with
    | base h => simp [baseV] at h
    | adt _ h => exact ⟨_, rfl, trl_rl h⟩
    | fo _ _ _ _ _ hf => obtain ⟨_, _, _, hf⟩ := hf; cases hf

/-- In a program with a custom equality, a data value is related only to itself. -/
theorem tru_eq_adt {c : Id} {tps : List Ty} {xs : List Value} {w : Value}
    (h : TRu O P (.ADTV c tps xs) w) (hc : anyEq (pSs P) = true) : w = .ADTV c tps xs := by
  obtain ⟨T, h⟩ := h
  cases h with
  | base h => simp [baseV] at h
  | adt _ _ heq => rw [heq hc]
  | fo _ _ _ _ _ hf => obtain ⟨_, _, _, hf⟩ := hf; cases hf

mutual
theorem tr_has_closure : ∀ {T : Ty} {a b : Value}, TR O P T a b → has_closure a = has_closure b
  | _, _, _, .base _ => rfl
  | _, _, _, .tuple h => by simp only [has_closure]; exact trl_has_closure h
  | _, _, _, .adt _ h _ => by simp only [has_closure]; exact trl_has_closure h
  | _, _, _, .fo _ _ _ _ _ hf hg => by
    obtain ⟨_, _, _, rfl⟩ := hf; obtain ⟨_, _, _, rfl⟩ := hg; rfl
  | _, _, _, .clo .. => rfl
  | _, _, _, .set _ | _, _, _, .bag _ | _, _, _, .map _ _ => rfl

theorem trl_has_closure : ∀ {Ts : List Ty} {xs ys : List Value}, TRL O P Ts xs ys →
    any_has_closure xs = any_has_closure ys
  | _, _, _, .nil => rfl
  | _, _, _, .cons h t => by
    simp only [any_has_closure]; rw [tr_has_closure h, trl_has_closure t]
end

theorem tru_has_closure {a b : Value} (h : TRu O P a b) : has_closure a = has_closure b :=
  let ⟨_, h⟩ := h; tr_has_closure h

variable (hO : O.Sound) {n : Int}
include hO

/-- The equality of values keeps the typed relation at any type. -/
theorem tru_hv : ∀ s, HVr O P (TRu O P) n s :=
  rr_value_eq_s hO structural_tru fun f c tps xs d tps2 ys a' b' hf ha hb v hv => by
    have hq := anyEq_of_sort_equality hf
    rw [tru_eq_adt ha hq, tru_eq_adt hb hq]
    exact ⟨n, fun m hm => (call_mono_all hO hm _ _ _ _).ok hv⟩

/-- The equality of values, and with it the operations of collections, keep the typed relation
at the type `T`. -/
theorem tr_hv (T : Ty) : ∀ s, HVr O P (TR O P T) n s := fun s a b a' b' ha hb hr1 hr2 =>
  tru_hv hO s a b a' b' ha hb ⟨T, hr1⟩ ⟨T, hr2⟩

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
