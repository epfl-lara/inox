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
  | .RefinementType _ T _ => tupI T
  | _ => []
termination_by T => sizeOf T

/-- The type of the elements of a set or bag type. -/
def elI : Ty → Ty
  | .SetType T | .BagType T => T
  | .RefinementType _ T _ => elI T
  | T => T

/-- The type of the keys of a map type. -/
def keyI : Ty → Ty
  | .MapType K _ => K
  | .RefinementType _ T _ => keyI T
  | T => T

/-- The type of the values of a map type. -/
def valI : Ty → Ty
  | .MapType _ V => V
  | .RefinementType _ T _ => valI T
  | T => T

/-- The types of the fields of the constructor `c` at a data type. -/
def adtI (P : Program) : Ty → Id → List Ty
  | .ADTType s tps, c => erase_all ((ctorTys (pCs P) (pSs P) s tps c).getD [])
  | .RefinementType _ T _, c => adtI P T c
  | _, _ => []
termination_by T => sizeOf T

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

theorem tr_leaf : ∀ {i : Ty} {a w : Value}, TR O P i a w → leafV a = true → w = a
  | _, _, _, .base _, _ => rfl
  | _, _, _, .refine h, hl => tr_leaf h hl
  | _, _, _, .fo _ _ _ _ _ hf _, hl => by obtain ⟨_, _, _, rfl⟩ := hf; simp [leafV] at hl
  | _, _, _, .tuple _, hl | _, _, _, .adt .., hl | _, _, _, .prop .., hl | _, _, _, .set _, hl
  | _, _, _, .bag _, hl | _, _, _, .map .., hl | _, _, _, .clo .., hl => by simp [leafV] at hl

theorem tr_tupleS : ∀ {i : Ty} {xs : List Value} {w : Value}, TR O P i (.TupleV xs) w →
    ∃ ys, w = .TupleV ys ∧ RLi (TR O P) (tupI i) xs ys
  | _, _, _, .base h => by simp [baseV] at h
  | _, _, _, .tuple h => ⟨_, rfl, by simp only [tupI]; exact trl_rli h⟩
  | _, _, _, .fo _ _ _ _ _ hf _ => by obtain ⟨_, _, _, hf⟩ := hf; cases hf
  | _, _, _, .refine h => by simp only [tupI]; exact tr_tupleS h

theorem tr_setS : ∀ {i : Ty} {t : Ty} {xs : List Value} {w : Value}, TR O P i (.SetV t xs) w →
    ∃ ys, w = .SetV t ys ∧ RL (TR O P (elI i)) xs ys
  | _, _, _, _, .base h => by simp [baseV] at h
  | _, _, _, _, .set h => ⟨_, rfl, by simp only [elI]; exact tre_rl h⟩
  | _, _, _, _, .fo _ _ _ _ _ hf _ => by obtain ⟨_, _, _, hf⟩ := hf; cases hf
  | _, _, _, _, .refine h => by simp only [elI]; exact tr_setS h

theorem tr_bagS : ∀ {i : Ty} {t : Ty} {xs : List BagEntry} {w : Value}, TR O P i (.BagV t xs) w →
    ∃ ys, w = .BagV t ys ∧ RB (TR O P (elI i)) xs ys
  | _, _, _, _, .base h => by simp [baseV] at h
  | _, _, _, _, .bag h => ⟨_, rfl, by simp only [elI]; exact trb_rb h⟩
  | _, _, _, _, .fo _ _ _ _ _ hf _ => by obtain ⟨_, _, _, hf⟩ := hf; cases hf
  | _, _, _, _, .refine h => by simp only [elI]; exact tr_bagS h

theorem tr_mapS : ∀ {i : Ty} {k t : Ty} {xs : List MapEntry} {d w : Value},
    TR O P i (.MapV k t xs d) w →
    ∃ ys d', w = .MapV k t ys d' ∧ RM (TR O P (keyI i)) (TR O P (valI i)) xs ys ∧
      TR O P (valI i) d d'
  | _, _, _, _, _, _, .base h => by simp [baseV] at h
  | _, _, _, _, _, _, .map h hd => ⟨_, _, rfl, by simp only [keyI, valI]; exact trm_rm h,
      by simp only [valI]; exact hd⟩
  | _, _, _, _, _, _, .fo _ _ _ _ _ hf _ => by obtain ⟨_, _, _, hf⟩ := hf; cases hf
  | _, _, _, _, _, _, .refine h => by simp only [keyI, valI]; exact tr_mapS h

theorem tr_adtS : ∀ {i : Ty} {c : Id} {tps : List Ty} {xs : List Value} {w : Value},
    TR O P i (.ADTV c tps xs) w → ∃ ys, w = .ADTV c tps ys ∧ RLi (TR O P) (adtI P i c) xs ys
  | _, _, _, _, _, .base h => by simp [baseV] at h
  | _, _, _, _, _, .adt hF h _ => ⟨_, rfl, by simp only [adtI, hF, Option.getD_some]; exact trl_rli h⟩
  | _, _, _, _, _, .fo _ _ _ _ _ hf _ => by obtain ⟨_, _, _, hf⟩ := hf; cases hf
  | _, _, _, _, _, .refine h => by simp only [adtI]; exact tr_adtS h

theorem structural_tr : Structural (TR O P) tupI elI keyI valI (adtI P) where
  leaf := tr_leaf
  tuple := tr_tupleS
  set := tr_setS
  bag := tr_bagS
  map := tr_mapS
  adt := tr_adtS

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

/-- A type without the refinements around it. -/
def unrefTy : Ty → Ty
  | .RefinementType _ T _ => unrefTy T
  | T => T

/-- At a data type whose sort has a custom equality, values are related only to themselves. -/
theorem tr_eq_sortEqU : ∀ {T : Ty} {a b : Value} {s : Id} {tps : List Ty}, TR O P T a b →
    unrefTy T = .ADTType s tps → sortEq (pSs P) s = true → b = a
  | _, _, _, _, _, .base h, hT, _ => by
    rename_i T0 _
    cases T0 <;> simp_all [baseV, unrefTy]
  | _, _, _, _, _, .adt _ _ heq, hT, hs => by
    simp only [unrefTy, Ty.ADTType.injEq] at hT; obtain ⟨rfl, -⟩ := hT; rw [heq hs]
  | _, _, _, _, _, .refine h, hT, hs => tr_eq_sortEqU h (by simpa only [unrefTy] using hT) hs
  | _, _, _, _, _, .tuple _, hT, _ | _, _, _, _, _, .fo .., hT, _ | _, _, _, _, _, .prop .., hT, _
  | _, _, _, _, _, .set _, hT, _ | _, _, _, _, _, .bag _, hT, _ | _, _, _, _, _, .map .., hT, _
  | _, _, _, _, _, .clo .., hT, _ => by simp [unrefTy] at hT

theorem tr_eq_sortEq {s : Id} {tps : List Ty} {a b : Value} (h : TR O P (.ADTType s tps) a b)
    (hs : sortEq (pSs P) s = true) : b = a :=
  tr_eq_sortEqU (s := s) (tps := tps) h rfl hs

/-- A data value of a constructor with a custom equality is related only to itself, at a data
type of its sort. -/
theorem tr_adt_sortEq {f : Id} : ∀ {T : Ty} {c : Id} {tps : List Ty} {xs : List Value} {a : Value},
    TR O P T (.ADTV c tps xs) a → sort_equality P c = some f →
    ∃ s tps', unrefTy T = .ADTType s tps' ∧ sortEq (pSs P) s = true ∧ a = .ADTV c tps xs
  | _, _, _, _, _, .base h, _ => by simp [baseV] at h
  | _, _, _, _, _, .fo _ _ _ _ _ hg _, _ => by obtain ⟨_, _, _, hg⟩ := hg; cases hg
  | _, _, _, _, _, .adt hF _ heq, hf => by
    have hs := sortEq_of_ctorTys hF hf
    exact ⟨_, _, rfl, hs, by rw [heq hs]⟩
  | _, _, _, _, _, .refine h, hf => by
    obtain ⟨s, tps', hT, hs, ha⟩ := tr_adt_sortEq h hf
    exact ⟨s, tps', by simpa only [unrefTy] using hT, hs, ha⟩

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
  | _, _, _, .refine h => tr_has_closure h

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
    obtain ⟨s0, tps0, hT, hs, rfl⟩ := tr_adt_sortEq ha hf
    rw [tr_eq_sortEqU hb hT hs]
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
