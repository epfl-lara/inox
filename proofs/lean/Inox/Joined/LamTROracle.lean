import Inox.Joined.FoEq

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

/-- The indices at which the typed relation relates values by their normal forms. -/
abbrev foI (P : Program) (i : Ty) : Prop := foTy (pSs P) (foSorts (pCs P) (pSs P)) i = true

/-- A type without the refinements around it. -/
def unrefTy : Ty → Ty
  | .RefinementType _ T _ => unrefTy T
  | T => T

theorem unref_fo_valTy {cs : List Constructor} {ss : List ADTSort} {E : List Id} : ∀ (T : Ty) (v : Value),
    (foTy ss E (unrefTy T) = foTy ss E T) ∧ (valTy cs ss (unrefTy T) v = valTy cs ss T v) ∧
      (∀ x U p, unrefTy T ≠ .RefinementType x U p)
  | .RefinementType _ T _, v => by
    simp only [unrefTy, foTy, valTy_refine]; exact unref_fo_valTy T v
  | .IntegerType, _ | .BooleanType, _ | .UnitType, _ | .CharType, _ | .RealType, _
  | .StringType, _ | .BVType .., _ | .FPType .., _ | .RoundingModeType, _ | .TypeParameter _, _
  | .TupleType _, _ | .SetType _, _ | .BagType _, _ | .MapType .., _ | .FunctionType .., _
  | .PropType, _ | .PiType .., _ | .SigmaType .., _ | .ADTType .., _ => by simp [unrefTy]

/-- The indices of maps of first-order keys, at which the typed relation may relate maps key
class by key class. -/
def mcI (P : Program) (i : Ty) : Prop :=
  ∃ K V, unrefTy i = .MapType K V ∧ foTy (pSs P) (foSorts (pCs P) (pSs P)) K = true


theorem tr_leaf : ∀ {i : Ty} {a w : Value}, ¬ foI P i → TR O P i a w → leafV a = true → w = a
  | _, _, _, _, .base _, _ => rfl
  | _, _, _, hn, .refine h, hl => tr_leaf (by simpa only [foI, foTy] using hn) h hl
  | _, _, _, hn, .perm hT _ _ _, _ => absurd hT hn
  | _, _, _, _, .fo _ _ _ _ _ hf _, hl => by obtain ⟨_, _, _, rfl⟩ := hf; simp [leafV] at hl
  | _, _, _, _, .tuple _, hl | _, _, _, _, .adt .., hl | _, _, _, _, .prop .., hl
  | _, _, _, _, .set _, hl | _, _, _, _, .bag _, hl | _, _, _, _, .map .., hl
  | _, _, _, _, .clo .., hl => by simp [leafV] at hl

theorem tr_tupleS : ∀ {i : Ty} {xs : List Value} {w : Value}, ¬ foI P i → TR O P i (.TupleV xs) w →
    ∃ ys, w = .TupleV ys ∧ RLi (TR O P) (tupI i) xs ys
  | _, _, _, _, .base h => by simp [baseV] at h
  | _, _, _, _, .tuple h => ⟨_, rfl, by simp only [tupI]; exact trl_rli h⟩
  | _, _, _, _, .fo _ _ _ _ _ hf _ => by obtain ⟨_, _, _, hf⟩ := hf; cases hf
  | _, _, _, hn, .refine h => by simp only [tupI]; exact tr_tupleS (by simpa only [foI, foTy] using hn) h
  | _, _, _, hn, .perm hT _ _ _ => absurd hT hn

theorem tr_setS : ∀ {i : Ty} {t : Ty} {xs : List Value} {w : Value}, ¬ foI P i → TR O P i (.SetV t xs) w →
    ∃ ys, w = .SetV t ys ∧ RL (TR O P (elI i)) xs ys
  | _, _, _, _, _, .base h => by simp [baseV] at h
  | _, _, _, _, _, .set h => ⟨_, rfl, by simp only [elI]; exact tre_rl h⟩
  | _, _, _, _, _, .fo _ _ _ _ _ hf _ => by obtain ⟨_, _, _, hf⟩ := hf; cases hf
  | _, _, _, _, hn, .refine h => by simp only [elI]; exact tr_setS (by simpa only [foI, foTy] using hn) h
  | _, _, _, _, hn, .perm hT _ _ _ => absurd hT hn

theorem tr_bagS : ∀ {i : Ty} {t : Ty} {xs : List BagEntry} {w : Value}, ¬ foI P i → TR O P i (.BagV t xs) w →
    ∃ ys, w = .BagV t ys ∧ RB (TR O P (elI i)) xs ys
  | _, _, _, _, _, .base h => by simp [baseV] at h
  | _, _, _, _, _, .bag h => ⟨_, rfl, by simp only [elI]; exact trb_rb h⟩
  | _, _, _, _, _, .fo _ _ _ _ _ hf _ => by obtain ⟨_, _, _, hf⟩ := hf; cases hf
  | _, _, _, _, hn, .refine h => by simp only [elI]; exact tr_bagS (by simpa only [foI, foTy] using hn) h
  | _, _, _, _, hn, .perm hT _ _ _ => absurd hT hn

theorem tr_mapS : ∀ {i : Ty} {k t : Ty} {xs : List MapEntry} {d w : Value},
    ¬ foI P i → ¬ mcI P i → TR O P i (.MapV k t xs d) w →
    ∃ ys d', w = .MapV k t ys d' ∧ RM (TR O P (keyI i)) (TR O P (valI i)) xs ys ∧
      TR O P (valI i) d d'
  | _, _, _, _, _, _, _, _, .base h => by simp [baseV] at h
  | _, _, _, _, _, _, _, _, .map h hd => ⟨_, _, rfl, by simp only [keyI, valI]; exact trm_rm h,
      by simp only [valI]; exact hd⟩
  | _, _, _, _, _, _, _, _, .fo _ _ _ _ _ hf _ => by obtain ⟨_, _, _, hf⟩ := hf; cases hf
  | _, _, _, _, _, _, hn, hm, .refine h => by
    simp only [keyI, valI]
    exact tr_mapS (by simpa only [foI, foTy] using hn) (by simpa only [mcI, unrefTy] using hm) h
  | _, _, _, _, _, _, hn, _, .perm hT _ _ _ => absurd hT hn
  | _, _, _, _, _, _, _, hm, .mapS hK _ _ => absurd ⟨_, _, rfl, hK⟩ hm

theorem tr_adtS : ∀ {i : Ty} {c : Id} {tps : List Ty} {xs : List Value} {w : Value},
    ¬ foI P i → TR O P i (.ADTV c tps xs) w → ∃ ys, w = .ADTV c tps ys ∧ RLi (TR O P) (adtI P i c) xs ys
  | _, _, _, _, _, _, .base h => by simp [baseV] at h
  | _, _, _, _, _, _, .adt hF h _ _ => ⟨_, rfl, by simp only [adtI, hF, Option.getD_some]; exact trl_rli h⟩
  | _, _, _, _, _, _, .fo _ _ _ _ _ hf _ => by obtain ⟨_, _, _, hf⟩ := hf; cases hf
  | _, _, _, _, _, hn, .refine h => by simp only [adtI]; exact tr_adtS (by simpa only [foI, foTy] using hn) h
  | _, _, _, _, _, hn, .perm hT _ _ _ => absurd hT hn

theorem structural_tr : Structural (TR O P) (foI P) (mcI P) tupI elI keyI valI (adtI P) where
  leaf := tr_leaf
  tuple := tr_tupleS
  set := tr_setS
  bag := tr_bagS
  map := tr_mapS
  adt := tr_adtS

theorem foTy_unref {ss : List ADTSort} {E : List Id} : ∀ {T : Ty} {s : Id} {tps : List Ty},
    foTy ss E T = true → unrefTy T = .ADTType s tps → sortEq ss s = false
  | .RefinementType _ T _, _, _, h, hu => foTy_unref (T := T) (by simpa only [foTy] using h)
      (by simpa only [unrefTy] using hu)
  | .ADTType _ _, _, _, h, hu => by
    simp only [unrefTy, Ty.ADTType.injEq] at hu; obtain ⟨rfl, rfl⟩ := hu
    simp only [foTy, Bool.and_eq_true, Bool.not_eq_true'] at h; exact h.1.1
  | .IntegerType, _, _, _, hu | .BooleanType, _, _, _, hu | .UnitType, _, _, _, hu
  | .CharType, _, _, _, hu | .RealType, _, _, _, hu | .StringType, _, _, _, hu
  | .BVType .., _, _, _, hu | .FPType .., _, _, _, hu | .RoundingModeType, _, _, _, hu
  | .TypeParameter _, _, _, _, hu | .TupleType _, _, _, _, hu | .SetType _, _, _, _, hu
  | .BagType _, _, _, _, hu | .MapType .., _, _, _, hu | .FunctionType .., _, _, _, hu
  | .PropType, _, _, _, hu | .PiType .., _, _, _, hu | .SigmaType .., _, _, _, hu => by simp [unrefTy] at hu

/-- A data value of a type is of a constructor of the sort under the type's refinements. -/
theorem valTy_adt_unref {cs : List Constructor} {ss : List ADTSort} {c : Id} {t : List Ty}
    {xs : List Value} : ∀ {T : Ty}, valTy cs ss T (.ADTV c t xs) = true →
    ∃ s tps Fs, unrefTy T = .ADTType s tps ∧ ctorTys cs ss s tps c = some Fs
  | .RefinementType _ T _, h => by
    simp only [valTy] at h; obtain ⟨s, tps, Fs, hu, hF⟩ := valTy_adt_unref h
    exact ⟨s, tps, Fs, by simpa only [unrefTy] using hu, hF⟩
  | .ADTType s tps, h => by
    simp only [valTy] at h
    split at h
    · exact ⟨s, tps, _, rfl, by assumption⟩
    · simp at h
  | .IntegerType, h | .BooleanType, h | .UnitType, h | .CharType, h | .RealType, h
  | .StringType, h | .BVType .., h | .FPType .., h | .RoundingModeType, h | .TypeParameter _, h
  | .TupleType _, h | .SetType _, h | .BagType _, h | .MapType .., h | .FunctionType .., h
  | .PropType, h | .PiType .., h | .SigmaType .., h => by simp [valTy, baseV] at h

theorem foTy_of_unref {ss : List ADTSort} {E : List Id} : ∀ {T : Ty},
    foTy ss E T = true → foTy ss E (unrefTy T) = true
  | .RefinementType _ T _, h => by simp only [unrefTy]; exact foTy_of_unref (T := T) (by simpa only [foTy] using h)
  | .IntegerType, h | .BooleanType, h | .UnitType, h | .CharType, h | .RealType, h
  | .StringType, h | .BVType .., h | .FPType .., h | .RoundingModeType, h | .TypeParameter _, h
  | .TupleType _, h | .SetType _, h | .BagType _, h | .MapType .., h | .FunctionType .., h
  | .PropType, h | .PiType .., h | .SigmaType .., h | .ADTType .., h => by simpa only [unrefTy] using h

/-- At a data type whose sort has a custom equality, values are related only to themselves. -/
theorem tr_eq_sortEqU : ∀ {T : Ty} {a b : Value} {s : Id} {tps : List Ty}, TR O P T a b →
    unrefTy T = .ADTType s tps → sortEq (pSs P) s = true → b = a
  | _, _, _, _, _, .base h, hT, _ => by
    rename_i T0 _
    cases T0 <;> simp_all [baseV]
  | _, _, _, _, _, .adt _ _ heq _, hT, hs => by
    simp only [unrefTy, Ty.ADTType.injEq] at hT; obtain ⟨rfl, -⟩ := hT; rw [heq hs]
  | _, _, _, _, _, .refine h, hT, hs => tr_eq_sortEqU h (by simpa only [unrefTy] using hT) hs
  | _, _, _, _, _, .perm hf _ _ _, hT, hs => by rw [foTy_unref hf hT] at hs; cases hs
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
  | _, _, _, _, _, .adt hF _ heq _, hf => by
    have hs := sortEq_of_ctorTys hF hf
    exact ⟨_, _, rfl, hs, by rw [heq hs]⟩
  | _, _, _, _, _, .refine h, hf => by
    obtain ⟨s, tps', hT, hs, ha⟩ := tr_adt_sortEq h hf
    exact ⟨s, tps', by simpa only [unrefTy] using hT, hs, ha⟩
  | _, _, _, _, _, .perm hT ha _ _, hf => by
    obtain ⟨s, tps, Fs, hu, hF⟩ := valTy_adt_unref ha
    have h2 := foTy_of_unref hT; rw [hu] at h2
    rw [sort_equality_none_of_fo hF h2] at hf; cases hf

mutual
theorem tr_has_closure : ∀ {T : Ty} {a b : Value}, TR O P T a b → has_closure a = has_closure b
  | _, _, _, .base _ => rfl
  | _, _, _, .tuple h => by simp only [has_closure]; exact trl_has_closure h
  | _, _, _, .adt _ h _ _ => by simp only [has_closure]; exact trl_has_closure h
  | _, _, _, .fo _ _ _ _ _ hf hg => by
    obtain ⟨_, _, _, rfl⟩ := hf; obtain ⟨_, _, _, rfl⟩ := hg; rfl
  | _, _, _, .clo .. => rfl
  | _, _, _, .prop .. => rfl
  | _, _, _, .set _ | _, _, _, .bag _ | _, _, _, .map _ _ | _, _, _, .mapS .. => rfl
  | _, _, _, .refine h => tr_has_closure h
  | _, _, _, .perm _ _ _ h => has_closure_of_canonP h

theorem trl_has_closure : ∀ {Ts : List Ty} {xs ys : List Value}, TRL O P Ts xs ys →
    any_has_closure xs = any_has_closure ys
  | _, _, _, .nil => rfl
  | _, _, _, .cons h t => by
    simp only [any_has_closure]; rw [tr_has_closure h, trl_has_closure t]
end

/-! ## Maps related key class by key class -/

theorem tr_unrefine {x : Id} {T : Ty} {p : Expr} {a b : Value}
    (h : TR O P (.RefinementType x T p) a b) : TR O P T a b := by
  cases h with
  | base h => simp [baseV] at h
  | refine h => exact h
  | perm hT ha hb hc =>
    exact .perm (by simpa only [foTy] using hT) (by rwa [valTy_refine] at ha)
      (by rwa [valTy_refine] at hb) hc

theorem tr_unref : ∀ {T : Ty} {a b : Value}, TR O P T a b → TR O P (unrefTy T) a b
  | .RefinementType _ T _, _, _, h => tr_unref (T := T) (tr_unrefine h)
  | .IntegerType, _, _, h | .BooleanType, _, _, h | .UnitType, _, _, h | .CharType, _, _, h
  | .RealType, _, _, h | .StringType, _, _, h | .BVType .., _, _, h | .FPType .., _, _, h
  | .RoundingModeType, _, _, h | .TypeParameter _, _, _, h | .TupleType _, _, _, h
  | .SetType _, _, _, h | .BagType _, _, _, h | .MapType .., _, _, h | .FunctionType .., _, _, h
  | .PropType, _, _, h | .PiType .., _, _, h | .SigmaType .., _, _, h | .ADTType .., _, _, h => h

/-- Entries related at first-order keys are related class by class. -/
theorem trm_cls {K V : Ty} (hK : foTy (pSs P) (foSorts (pCs P) (pSs P)) K = true) :
    ∀ {xs ys : List MapEntry}, TRM O P K V xs ys → ∀ κ, TRM O P K V (clsE κ xs) (clsE κ ys)
  | _, _, .nil, κ => by simp only [clsE, List.filter_nil]; exact .nil
  | _, _, .cons (a := a) (b := b) h hv t, κ => by
    have hk : eqKey a = eqKey b := eqKey_of_canonP (tr_fo h hK)
    have ih := trm_cls hK t κ
    simp only [clsE] at ih ⊢
    by_cases hc : eqKey a = κ
    · rw [List.filter_cons_of_pos (by simp [entryKey, hc]),
        List.filter_cons_of_pos (by simp [entryKey, ← hk, hc])]
      exact .cons h hv ih
    · rw [List.filter_cons_of_neg (by simp [entryKey, hc]),
        List.filter_cons_of_neg (by simp [entryKey, ← hk, hc])]
      exact ih

theorem trm_nil_iff {K V : Ty} {xs ys : List MapEntry} (h : TRM O P K V xs ys) : xs = [] ↔ ys = [] := by
  cases h <;> simp

theorem lookupK_rel {K V : Ty} {κ : Int} {xs ys : List MapEntry} {d d' : Value}
    (h : TRM O P K V (clsE κ xs) (clsE κ ys)) (hd : TR O P V d d') :
    TR O P V (lookupK κ xs d) (lookupK κ ys d') := by
  unfold lookupK
  generalize clsE κ xs = l1 at h ⊢
  generalize clsE κ ys = l2 at h ⊢
  cases h with
  | nil => exact hd
  | cons _ hv _ => exact hv

theorem lookupK_mem (κ : Int) (xs : List MapEntry) (d : Value) :
    lookupK κ xs d = d ∨ ∃ x ∈ xs, lookupK κ xs d = entryVal x := by
  unfold lookupK
  cases h : (clsE κ xs).head? with
  | none => exact .inl rfl
  | some x => exact .inr ⟨x, (List.mem_filter.mp (List.mem_of_mem_head? h)).1, rfl⟩

theorem map_shape {cs : List Constructor} {ss : List ADTSort} {K V : Ty} {v : Value}
    (h : valTy cs ss (.MapType K V) v = true) : ∃ kt vt xs d, v = .MapV kt vt xs d ∧
      (∀ x ∈ xs, valTy cs ss K (entryKey x) = true ∧ valTy cs ss V (entryVal x) = true) ∧
      valTy cs ss V d = true := by
  cases v <;> simp only [valTy, baseV, Bool.false_eq_true, Bool.and_eq_true] at h
  exact ⟨_, _, _, _, rfl, valMap_iff.mp h.1, h.2⟩

/-- Maps related at a type of first-order keys and other values are related class by class. -/
theorem tr_map_cls {K V kt vt : Ty} {xs : List MapEntry} {d u' : Value}
    (hK : foTy (pSs P) (foSorts (pCs P) (pSs P)) K = true) (hn : ¬ foI P (.MapType K V))
    (h : TR O P (.MapType K V) (.MapV kt vt xs d) u') :
    ∃ ys d', u' = .MapV kt vt ys d' ∧ (∀ κ, TRM O P K V (clsE κ xs) (clsE κ ys)) ∧ TR O P V d d' := by
  cases h with
  | base h => simp [baseV] at h
  | map h hd => exact ⟨_, _, rfl, trm_cls hK h, hd⟩
  | mapS _ h hd => exact ⟨_, _, rfl, h, hd⟩
  | perm hT => exact absurd hT hn

/-- More fuel keeps the results of the calls of the program's functions. -/
def CallMono (O : Oracle) (P : Program) : Prop :=
  ∀ (g : Bool) (n m : Int), n ≤ m → ∀ f tps tenv vs,
    Le (call O P g n f tps tenv vs) (call O P g m f tps tenv vs)

/-- A sound oracle's calls are monotone in the fuel. -/
theorem callMono_of_sound {O : Oracle} {P : Program} (hO : O.Sound) : CallMono O P :=
  fun _ _ _ hnm f tps tenv vs => call_mono_all hO hnm f tps tenv vs

variable (hO : O.SoundRest) {n : Int}
include hO

/-- At a first-order type, the equality of values compares their normal forms, which related
values share. -/
theorem tr_fo_hv {T : Ty} (hT : foI P T) (s : Nat) : HVr O P (TR O P T) n s := by
  intro a b a' b' _ _ ha hb r hr
  rw [value_eq_canonD hO hT (tr_valTy ha) (tr_valTy hb)] at hr
  cases hr
  refine ⟨0, _, rfl, fun m _ => ?_⟩
  dsimp only
  rw [value_eq_canonD hO hT (tr_valTy_r ha) (tr_valTy_r hb), canonD_of_canonP (tr_fo ha hT),
    canonD_of_canonP (tr_fo hb hT)]

/-- With first-order keys, the comparison of the entries of maps compares the values of the
classes of the keys. -/
theorem se_of {K : Ty} (hK : foTy (pSs P) (foSorts (pCs P) (pSs P)) K = true) {xs ys : List MapEntry}
    {d e : Value} {m : Int} {B : Int → Bool}
    (hx : ∀ x ∈ xs, valTy (pCs P) (pSs P) K (entryKey x) = true)
    (hy : ∀ y ∈ ys, valTy (pCs P) (pSs P) K (entryKey y) = true) : ∀ {ks : List MapEntry},
    (∀ k ∈ ks, valTy (pCs P) (pSs P) K (entryKey k) = true) →
    (∀ k ∈ ks, O.value_eq P m (lookupK (eqKey (entryKey k)) xs d) (lookupK (eqKey (entryKey k)) ys e) =
      .Ok (B (eqKey (entryKey k)))) →
    O.same_entries P m ks xs d ys e = .Ok (ks.all fun k => B (eqKey (entryKey k)))
  | [], _, _ => by rw [hO.same_entries]; rfl
  | .MapEntry k w :: ks, hk, hv => by
    have hk0 := hk _ List.mem_cons_self
    simp only [entryKey] at hk0
    have hv0 := hv _ List.mem_cons_self
    simp only [entryKey, lookupK] at hv0
    rw [hO.same_entries]; dsimp only
    rw [map_get_fo hO hK hk0 hx, map_get_fo hO hK hk0 hy]; dsimp only
    rw [hv0]; dsimp only
    rw [se_of hK hx hy (fun z hz => hk z (List.mem_cons_of_mem _ hz))
      (fun z hz => hv z (List.mem_cons_of_mem _ hz))]
    simp [List.all_cons, entryKey]

theorem se_ok {K : Ty} (hK : foTy (pSs P) (foSorts (pCs P) (pSs P)) K = true) {xs ys : List MapEntry}
    {d e : Value} (hx : ∀ x ∈ xs, valTy (pCs P) (pSs P) K (entryKey x) = true)
    (hy : ∀ y ∈ ys, valTy (pCs P) (pSs P) K (entryKey y) = true) : ∀ {ks : List MapEntry} {r : Bool},
    (∀ k ∈ ks, valTy (pCs P) (pSs P) K (entryKey k) = true) →
    O.same_entries P n ks xs d ys e = .Ok r → ∀ k ∈ ks, ∃ b,
      O.value_eq P n (lookupK (eqKey (entryKey k)) xs d) (lookupK (eqKey (entryKey k)) ys e) = .Ok b
  | [], _, _, _ => by simp
  | .MapEntry k w :: ks, r, hk, h => by
    have hk0 := hk _ List.mem_cons_self
    simp only [entryKey] at hk0
    rw [hO.same_entries] at h; dsimp only at h
    rw [map_get_fo hO hK hk0 hx, map_get_fo hO hK hk0 hy] at h; dsimp only at h
    split at h
    · rename_i b hb
      split at h
      · rename_i o ho
        intro z hz
        rcases List.mem_cons.mp hz with rfl | hz
        · exact ⟨b, by simp only [entryKey, lookupK]; exact hb⟩
        · exact se_ok hK hx hy (fun z hz => hk z (List.mem_cons_of_mem _ hz)) ho z hz
      · cases h
      · cases h
    · cases h
    · cases h

omit hO in
theorem mem_clsE_self {es : List MapEntry} {k : MapEntry} (h : k ∈ es) : k ∈ clsE (eqKey (entryKey k)) es := by
  simp only [clsE]; exact List.mem_filter.mpr ⟨h, by simp⟩

/-- Comparisons of the entries of maps related class by class at first-order keys give eventually
the same results. -/
theorem se_cls {K V : Ty} (hK : foTy (pSs P) (foSorts (pCs P) (pSs P)) K = true) {s : Nat}
    (HVv : HVr O P (TR O P V) n s) {xs xs' ys ys' : List MapEntry} {d d' e e' : Value}
    (hX : ∀ κ, TRM O P K V (clsE κ xs) (clsE κ xs')) (hY : ∀ κ, TRM O P K V (clsE κ ys) (clsE κ ys'))
    (hd : TR O P V d d') (he : TR O P V e e')
    (hsx : ∀ x ∈ xs, sizeOf (entryVal x) < s) (hsy : ∀ y ∈ ys, sizeOf (entryVal y) < s)
    (hsd : sizeOf d < s) (hse : sizeOf e < s)
    (hvx : ∀ x ∈ xs, valTy (pCs P) (pSs P) K (entryKey x) = true)
    (hvx' : ∀ x ∈ xs', valTy (pCs P) (pSs P) K (entryKey x) = true)
    (hvy : ∀ y ∈ ys, valTy (pCs P) (pSs P) K (entryKey y) = true)
    (hvy' : ∀ y ∈ ys', valTy (pCs P) (pSs P) K (entryKey y) = true)
    {ks ks' : List MapEntry} (hvk : ∀ k ∈ ks, valTy (pCs P) (pSs P) K (entryKey k) = true)
    (hvk' : ∀ k ∈ ks', valTy (pCs P) (pSs P) K (entryKey k) = true)
    (hks : ∀ κ, clsE κ ks = [] ↔ clsE κ ks' = []) :
    ER Eq (O.same_entries P n ks xs d ys e) (fun m => O.same_entries P m ks' xs' d' ys' e') := by
  intro r hr
  have hok := se_ok hO hK hvx hvy hvk hr
  let B : Int → Bool := fun κ =>
    match O.value_eq P n (lookupK κ xs d) (lookupK κ ys e) with
    | .Ok b => b
    | _ => false
  have hB : ∀ k ∈ ks, O.value_eq P n (lookupK (eqKey (entryKey k)) xs d)
      (lookupK (eqKey (entryKey k)) ys e) = .Ok (B (eqKey (entryKey k))) := fun k hk => by
    obtain ⟨b, hb⟩ := hok k hk
    simp only [B, hb]
  rw [se_of hO hK hvx hvy hvk hB] at hr
  cases hr
  have hsz : ∀ κ (l : List MapEntry) (δ : Value), (∀ x ∈ l, sizeOf (entryVal x) < s) → sizeOf δ < s →
      sizeOf (lookupK κ l δ) < s := fun κ l δ hl hδ => by
    rcases lookupK_mem κ l δ with h | ⟨x, hx, h⟩ <;> rw [h]
    · exact hδ
    · exact hl x hx
  have hev : ∀ κ, clsE κ ks ≠ [] → ∃ N, ∀ m, N ≤ m →
      O.value_eq P m (lookupK κ xs' d') (lookupK κ ys' e') = .Ok (B κ) := by
    intro κ hne
    obtain ⟨k, hk⟩ := List.exists_mem_of_ne_nil _ hne
    have hkκ : eqKey (entryKey k) = κ := by
      have := (List.mem_filter.mp hk).2; simpa only [decide_eq_true_eq] using this
    have hb := hB k (List.mem_filter.mp hk).1
    rw [hkκ] at hb
    obtain ⟨N, b', hbb, hN⟩ := HVv _ _ _ _ (hsz κ xs d hsx hsd) (hsz κ ys e hsy hse)
      (lookupK_rel (hX κ) hd) (lookupK_rel (hY κ) he) _ hb
    subst hbb
    exact ⟨N, hN⟩
  have hall : ∀ l : List MapEntry, (∀ k ∈ l, clsE (eqKey (entryKey k)) ks ≠ []) → ∃ N, ∀ m, N ≤ m →
      ∀ k ∈ l, O.value_eq P m (lookupK (eqKey (entryKey k)) xs' d') (lookupK (eqKey (entryKey k)) ys' e') =
        .Ok (B (eqKey (entryKey k))) := by
    intro l
    induction l with
    | nil => intro _; exact ⟨0, fun _ _ k hk => by cases hk⟩
    | cons k l ih =>
      intro h
      obtain ⟨N1, h1⟩ := hev _ (h k List.mem_cons_self)
      obtain ⟨N2, h2⟩ := ih fun z hz => h z (List.mem_cons_of_mem _ hz)
      refine ⟨max N1 N2, fun m hm z hz => ?_⟩
      rcases List.mem_cons.mp hz with rfl | hz
      · exact h1 m (le_of_max_le_left hm)
      · exact h2 m (le_of_max_le_right hm) z hz
  have hcls' : ∀ k ∈ ks', clsE (eqKey (entryKey k)) ks ≠ [] := fun k hk =>
    (not_congr (hks _)).mpr (List.ne_nil_of_mem (mem_clsE_self hk))
  obtain ⟨N, hN⟩ := hall ks' hcls'
  refine ⟨N, _, rfl, fun m hm => ?_⟩
  dsimp only
  rw [se_of hO hK hvx' hvy' hvk' (hN m hm)]
  congr 1
  rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
  have hcls : ∀ k ∈ ks, ∃ k' ∈ ks', eqKey (entryKey k') = eqKey (entryKey k) := fun k hk => by
    obtain ⟨k', hk'⟩ := List.exists_mem_of_ne_nil _
      ((not_congr (hks _)).mp (List.ne_nil_of_mem (mem_clsE_self hk)))
    exact ⟨k', (List.mem_filter.mp hk').1, by simpa only [decide_eq_true_eq] using (List.mem_filter.mp hk').2⟩
  have hcls2 : ∀ k ∈ ks', ∃ k' ∈ ks, eqKey (entryKey k') = eqKey (entryKey k) := fun k hk => by
    obtain ⟨k', hk'⟩ := List.exists_mem_of_ne_nil _ (hcls' k hk)
    exact ⟨k', (List.mem_filter.mp hk').1, by simpa only [decide_eq_true_eq] using (List.mem_filter.mp hk').2⟩
  constructor
  · intro h k hk
    obtain ⟨k', hk', he⟩ := hcls k hk
    rw [← he]; exact h k' hk'
  · intro h k hk
    obtain ⟨k', hk', he⟩ := hcls2 k hk
    rw [← he]; exact h k' hk'

/-- At maps of first-order keys and other values, related class by class, the equality of values
gives eventually the same results, given that of their parts. -/
theorem tr_mc_hv {i : Ty} (s : Nat) (hn : ¬ foI P i) (hm : mcI P i)
    (ih : ∀ j, HVr O P (TR O P j) n s) : HVr O P (TR O P i) n (s + 1) := by
  obtain ⟨K, V, hu, hK⟩ := hm
  have hnm : ¬ foI P (.MapType K V) := by
    intro h; apply hn
    have := (unref_fo_valTy (cs := pCs P) (ss := pSs P) (E := foSorts (pCs P) (pSs P)) i .UnitV).1
    simp only [foI] at h ⊢; rw [← this, hu]; exact h
  intro a b a' b' hsa hsb ha hb r hr
  have ha := tr_unref ha; rw [hu] at ha
  have hb := tr_unref hb; rw [hu] at hb
  obtain ⟨kt, vt, xs, d, rfl, hvx, -⟩ := map_shape (tr_valTy ha)
  obtain ⟨kt2, vt2, ys, e, rfl, hvy, -⟩ := map_shape (tr_valTy hb)
  have hva' := tr_valTy_r ha
  have hvb' := tr_valTy_r hb
  obtain ⟨xs', d', rfl, hX, hd⟩ := tr_map_cls hK hnm ha
  obtain ⟨ys', e', rfl, hY, he⟩ := tr_map_cls hK hnm hb
  obtain ⟨_, _, _, _, h1, hvx', -⟩ := map_shape hva'
  obtain ⟨_, _, _, _, h2, hvy', -⟩ := map_shape hvb'
  simp only [Value.MapV.injEq] at h1 h2
  obtain ⟨-, -, rfl, rfl⟩ := h1
  obtain ⟨-, -, rfl, rfl⟩ := h2
  simp only [Value.MapV.sizeOf_spec] at hsa hsb
  have sx : ∀ x ∈ xs, sizeOf (entryVal x) < s := fun x hx => by
    have := List.sizeOf_lt_of_mem hx
    obtain ⟨k, v⟩ := x
    simp only [MapEntry.MapEntry.sizeOf_spec, entryVal] at this ⊢; omega
  have sy : ∀ y ∈ ys, sizeOf (entryVal y) < s := fun x hx => by
    have := List.sizeOf_lt_of_mem hx
    obtain ⟨k, v⟩ := x
    simp only [MapEntry.MapEntry.sizeOf_spec, entryVal] at this ⊢; omega
  have hkx : ∀ κ, clsE κ xs = [] ↔ clsE κ xs' = [] := fun κ => trm_nil_iff (hX κ)
  have hky : ∀ κ, clsE κ ys = [] ↔ clsE κ ys' = [] := fun κ => trm_nil_iff (hY κ)
  have kx := fun x hx => (hvx x hx).1
  have kx' := fun x hx => (hvx' x hx).1
  have ky := fun x hx => (hvy x hx).1
  have ky' := fun x hx => (hvy' x hx).1
  rw [hO.value_eq] at hr; dsimp only at hr
  split at hr
  · rename_i same heq
    refine absorbV (ih V d e d' e' (by omega) (by omega) hd he same heq) ?_
    intro c hc; subst hc
    by_cases hs : same = true
    · subst hs
      rw [dite_eq_left rfl] at hr
      split at hr
      · rename_i l hl
        refine absorbV (se_cls hO hK (ih V) hX hY hd he sx sy (by omega) (by omega) kx kx' ky ky'
          kx kx' hkx l hl) ?_
        intro c hc; subst hc
        by_cases hl2 : l = true
        · subst hl2
          rw [dite_eq_left rfl] at hr
          refine absorbV (se_cls hO hK (ih V) hX hY hd he sx sy (by omega) (by omega) kx kx' ky ky'
            ky ky' hky r hr) ?_
          intro c hc; subst hc
          exact closeV 0 r (fun m _ h3 h2 h1 => by
            dsimp only; rw [hO.value_eq]; simp only [h1, h2, dite_true]; exact h3) rfl
        · rw [dite_eq_right hl2] at hr
          exact closeV 0 r (fun m _ h2 h1 => by
            dsimp only; rw [hO.value_eq]
            simp only [h1, h2, hl2, dite_true, Bool.false_eq_true, dite_false]; exact hr) rfl
      · cases hr
      · cases hr
    · rw [dite_eq_right hs] at hr
      exact closeV 0 r (fun m _ h1 => by
        dsimp only; rw [hO.value_eq]; simp only [h1, hs, Bool.false_eq_true, dite_false]; exact hr) rfl
  · cases hr
  · cases hr

/-- The equality of values, and with it the operations of collections, keep the typed relation
at any type. -/
theorem tr_hv (hM : CallMono O P) (T : Ty) : ∀ s, HVr O P (TR O P T) n s := fun s =>
  rr_value_eq_s hO structural_tr (fun i hi s => tr_fo_hv hO hi s)
    (fun i s hn hm ih => tr_mc_hv hO s hn hm ih) (fun i f c tps xs d tps2 ys a' b' hf ha hb v hv => by
    obtain ⟨s0, tps0, hT, hs, rfl⟩ := tr_adt_sortEq ha hf
    rw [tr_eq_sortEqU hb hT hs]
    exact ⟨n, fun m hm => (le_value_eq' hO (hM false _ _ hm) _ _).ok hv⟩) s T

omit hO in
theorem tr_hc (T : Ty) : ∀ a b, TR O P T a b → has_closure a = has_closure b :=
  fun _ _ h => tr_has_closure h

end

/-! ## Tuples and data values of the typed relation -/

section
variable {O : Oracle} {P : Program}

/-- Values of first-order types with the same normal forms up to order are related. -/
theorem trl_perm : ∀ {Ts : List Ty} {xs ys : List Value},
    foTys (pSs P) (foSorts (pCs P) (pSs P)) Ts = true → valTys (pCs P) (pSs P) Ts xs = true →
    valTys (pCs P) (pSs P) Ts ys = true → canonPs xs = canonPs ys → TRL O P Ts xs ys
  | [], [], [], _, _, _, _ => .nil
  | T :: Ts, x :: xs, y :: ys, hT, hx, hy, h => by
    simp only [foTys, valTys, canonPs, Bool.and_eq_true, List.cons.injEq] at hT hx hy h
    exact .cons (.perm hT.1 hx.1 hy.1 h.1) (trl_perm hT.2 hx.2 hy.2 h.2)
  | [], _ :: _, _, _, hx, _, _ | _ :: _, [], _, _, hx, _, _ => by simp [valTys] at hx
  | [], [], _ :: _, _, _, hy, _ | _ :: _, _ :: _, [], _, _, hy, _ => by simp [valTys] at hy

/-- Values related at a tuple type are tuples whose elements are related. -/
theorem tr_tuple_cases {Ts : List Ty} {a b : Value} (h : TR O P (.TupleType Ts) a b) :
    ∃ xs ys, a = .TupleV xs ∧ b = .TupleV ys ∧ TRL O P Ts xs ys := by
  cases h with
  | base h => simp [baseV] at h
  | tuple h => exact ⟨_, _, rfl, rfl, h⟩
  | perm hT ha hb hc =>
    cases a <;> simp only [valTy, baseV, Bool.false_eq_true] at ha
    cases b <;> simp only [valTy, baseV, Bool.false_eq_true] at hb
    simp only [canonP, Value.TupleV.injEq] at hc
    exact ⟨_, _, rfl, rfl, trl_perm (by simpa only [foTy] using hT) ha hb hc⟩

/-- Values related at a data type are data values of one constructor whose fields are related. -/
theorem tr_adt_cases {s : Id} {tps : List Ty} {a b : Value} (h : TR O P (.ADTType s tps) a b) :
    ∃ c t xs ys Fs, a = .ADTV c t xs ∧ b = .ADTV c t ys ∧
      ctorTys (pCs P) (pSs P) s tps c = some Fs ∧ TRL O P (erase_all Fs) xs ys ∧
      (sortEq (pSs P) s = true → ys = xs) := by
  cases h with
  | base h => simp [baseV] at h
  | adt hF h heq => exact ⟨_, _, _, _, _, rfl, rfl, hF, h, heq⟩
  | perm hT ha hb hc =>
    cases a <;> simp only [valTy, baseV, Bool.false_eq_true] at ha
    cases b <;> simp only [valTy, baseV, Bool.false_eq_true] at hb
    rename_i c t xs c' t' ys
    simp only [canonP, Value.ADTV.injEq] at hc
    obtain ⟨rfl, rfl, hc⟩ := hc
    split at ha
    · rename_i Fs hF
      rw [hF] at hb
      simp only [Bool.and_eq_true] at ha hb
      refine ⟨_, _, _, _, _, rfl, rfl, hF, trl_perm (ctorTys_foTys hF hT) ha.2 hb.2 hc, fun hs => ?_⟩
      simp only [foTy, hs, Bool.not_true, Bool.false_and, Bool.false_eq_true] at hT
    · simp at ha

end

/-! ## Collections of the typed relation -/

section
variable {O : Oracle} {P : Program}

theorem tr_set_elems {T : Ty} {s s' : Value} (hn : ¬ foI P (.SetType T))
    (h : TR O P (.SetType T) s s') : RL (TR O P T) (set_elems s) (set_elems s') := by
  cases h with
  | base h => simp [baseV] at h
  | perm hT => exact absurd hT hn
  | set h => exact tre_rl h

theorem tr_set_with {T : Ty} {s s' : Value} {xs ys : List Value} (hn : ¬ foI P (.SetType T))
    (h : TR O P (.SetType T) s s') (hx : RL (TR O P T) xs ys) :
    TR O P (.SetType T) (set_with s xs) (set_with s' ys) := by
  cases h with
  | base h => simp [baseV] at h
  | perm hT => exact absurd hT hn
  | set _ => exact .set (rl_tre hx)

theorem tr_bag_entries {T : Ty} {s s' : Value} (h : TR O P (.BagType T) s s') :
    RB (TR O P T) (bag_entries s) (bag_entries s') := by
  cases h with
  | base h => simp [baseV] at h
  | bag h => exact trb_rb h
  | perm hT => simp [foTy] at hT

theorem tr_bag_with {T : Ty} {s s' : Value} {xs ys : List BagEntry} (h : TR O P (.BagType T) s s')
    (hx : RB (TR O P T) xs ys) : TR O P (.BagType T) (bag_with s xs) (bag_with s' ys) := by
  cases h with
  | base h => simp [baseV] at h
  | bag _ => exact .bag (rb_trb hx)
  | perm hT => simp [foTy] at hT

/-- Maps related at a map type have related entries and defaults. -/
theorem tr_map_inv {K V : Ty} {m m' : Value} (hn : ¬ foTy (pSs P) (foSorts (pCs P) (pSs P)) K = true)
    (h : TR O P (.MapType K V) m m') :
    ∃ k t xs ys d d', m = .MapV k t xs d ∧ m' = .MapV k t ys d' ∧
      RM (TR O P K) (TR O P V) xs ys ∧ TR O P V d d' := by
  cases h with
  | base h => simp [baseV] at h
  | map h hd => exact ⟨_, _, _, _, _, _, rfl, rfl, trm_rm h, hd⟩
  | perm hT => simp only [foTy, Bool.and_eq_true] at hT; exact absurd hT.1 hn
  | mapS hK => exact absurd hK hn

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
      | perm hT ha hb hc =>
        cases w'
        case SetV =>
          exact ⟨N, _, .perm hT ha hb hc, fun m hm => by
            dsimp only at hN ⊢; rw [eval_set, hN m hm]⟩
        all_goals simp [valTy, baseV] at hb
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
      | perm hT => simp [foTy] at hT
    · cases hv
  all_goals cases hv

end

/-! ## Operations of sets and maps of the typed relation

At first-order element types, related sets and maps may list their elements in other orders, and
the operations compare their elements by their normal forms (`Joined/FoEq.lean`); at other types,
they are related element by element (`Joined/RelOracle.lean`). -/

section
variable {O : Oracle} {P : Program}

/-- Sets that are related once their elements are replaced. -/
def TSetRel (O : Oracle) (P : Program) (T : Ty) (u u' : Value) (zs zs' : List Value) : Prop :=
  TR O P (.SetType T) (set_with u zs) (set_with u' zs')

/-- Maps that are related once their entries are replaced. -/
def TMapRel (O : Oracle) (P : Program) (K V kt vt kt' vt' : Ty) (d d' : Value) (zs zs' : List MapEntry) : Prop :=
  TR O P (.MapType K V) (.MapV kt vt zs d) (.MapV kt' vt' zs' d')

theorem er_mono {α β : Type} {R R' : α → β → Prop} {r : Result α} {g : Int → Result β}
    (h : ER R r g) (hR : ∀ a b, R a b → R' a b) : ER R' r g := fun a ha => by
  obtain ⟨N, b, hab, hN⟩ := h a ha
  exact ⟨N, b, hR a b hab, hN⟩

/-- Sets related at a first-order type have the same elements of each class. -/
theorem tr_set_fo {T : Ty} {u u' : Value} (hT : foI P (.SetType T)) (h : TR O P (.SetType T) u u') :
    ∃ t t' xs ys, u = .SetV t xs ∧ u' = .SetV t' ys ∧ erase t = erase t' ∧
      (∀ x ∈ xs, valTy (pCs P) (pSs P) T x = true) ∧
      (∀ y ∈ ys, valTy (pCs P) (pSs P) T y = true) ∧ ClassEq xs ys := by
  have ha := tr_valTy h
  have hb := tr_valTy_r h
  have hc := tr_fo h hT
  cases u <;> simp only [valTy, baseV, Bool.false_eq_true] at ha
  cases u' <;> simp only [valTy, baseV, Bool.false_eq_true] at hb
  obtain ⟨het, hce⟩ := canonP_set_iff.mp hc
  exact ⟨_, _, _, _, rfl, rfl, het, valAll_iff.mp ha, valAll_iff.mp hb, hce⟩

theorem tr_set_of_classEq {T t t' : Ty} {xs ys : List Value} (hT : foI P (.SetType T))
    (ht : erase t = erase t')
    (hx : ∀ x ∈ xs, valTy (pCs P) (pSs P) T x = true) (hy : ∀ y ∈ ys, valTy (pCs P) (pSs P) T y = true)
    (h : ClassEq xs ys) : TR O P (.SetType T) (.SetV t xs) (.SetV t' ys) :=
  .perm hT (by simp only [valTy]; exact valAll_iff.mpr hx) (by simp only [valTy]; exact valAll_iff.mpr hy)
    (canonP_set_iff.mpr ⟨ht, h⟩)

theorem foI_set {T : Ty} (h : foI P (.SetType T)) : foTy (pSs P) (foSorts (pCs P) (pSs P)) T = true := by
  simpa only [foI, foTy] using h

theorem classEq_forall_exists_mp {xs xs' ys ys' : List Value} (hx : ClassEq xs xs') (hy : ClassEq ys ys')
    (h : ∀ x ∈ xs, ∃ y ∈ ys, canonD y = canonD x) : ∀ x ∈ xs', ∃ y ∈ ys', canonD y = canonD x := by
  intro x' hx'
  obtain ⟨x, hx0, hxx⟩ := classEq_mem (classEq_symm hx) hx'
  exact (classEq_exists hy (eqKey_of_canonP hxx)).mp (h x hx0)

variable (hO : O.SoundRest) {n : Int}
include hO

theorem er_set_contains (hM : CallMono O P) {T : Ty} {u u' w w' : Value} (huu : TR O P (.SetType T) u u')
    (hww : TR O P T w w') :
    ER Eq (O.set_contains P n (set_elems u) w) (fun m => O.set_contains P m (set_elems u') w') := by
  by_cases hfo : foI P (.SetType T)
  · obtain ⟨t, t', xs, ys, rfl, rfl, het, hx, hy, hc⟩ := tr_set_fo hfo huu
    have hT := foI_set hfo
    intro r hr
    simp only [set_elems] at hr ⊢
    rw [set_contains_fo hO hT hx (tr_valTy hww)] at hr; cases hr
    refine ⟨0, _, rfl, fun m _ => ?_⟩
    rw [set_contains_fo hO hT hy (tr_valTy_r hww)]
    exact congrArg _ (decide_eq_decide.mpr (classEq_exists hc (eqKey_of_canonP (tr_fo hww hT))).symm)
  · exact rr_set_contains' hO (tr_hv hO hM _) (tr_set_elems hfo huu) hww

theorem er_subset (hM : CallMono O P) {T : Ty} {u u' w w' : Value} (huu : TR O P (.SetType T) u u')
    (hww : TR O P (.SetType T) w w') :
    ER Eq (O.subset P n (set_elems u) (set_elems w)) (fun m => O.subset P m (set_elems u') (set_elems w')) := by
  by_cases hfo : foI P (.SetType T)
  · obtain ⟨t, t', xs, xs', rfl, rfl, het, hx, hx', hcx⟩ := tr_set_fo hfo huu
    obtain ⟨t2, t2', ys, ys', rfl, rfl, -, hy, hy', hcy⟩ := tr_set_fo hfo hww
    have hT := foI_set hfo
    intro r hr
    simp only [set_elems] at hr ⊢
    rw [subset_fo hO hT hx hy] at hr; cases hr
    refine ⟨0, _, rfl, fun m _ => ?_⟩
    rw [subset_fo hO hT hx' hy']
    exact congrArg _ (decide_eq_decide.mpr ⟨classEq_forall_exists_mp (classEq_symm hcx) (classEq_symm hcy),
      classEq_forall_exists_mp hcx hcy⟩)
  · exact rr_subset' hO (tr_hv hO hM _) (tr_set_elems hfo huu) (tr_set_elems hfo hww)

theorem er_set_insert (hM : CallMono O P) {T : Ty} {u u' w w' : Value} (huu : TR O P (.SetType T) u u')
    (hww : TR O P T w w') :
    ER (TSetRel O P T u u')
      (set_insert O P n (set_elems u) w) (fun m => set_insert O P m (set_elems u') w') := by
  by_cases hfo : foI P (.SetType T)
  · obtain ⟨t, t', xs, ys, rfl, rfl, het, hx, hy, hc⟩ := tr_set_fo hfo huu
    have hT := foI_set hfo
    have hw := tr_valTy hww
    have hw' := tr_valTy_r hww
    have he := classEq_exists hc (eqKey_of_canonP (tr_fo hww hT))
    intro r hr
    simp only [set_elems] at hr ⊢
    rw [set_insert_fo hO hT hx hw] at hr; cases hr
    refine ⟨0, _, ?_, fun m _ => by rw [set_insert_fo hO hT hy hw']⟩
    simp only [TSetRel, set_with]
    by_cases h : ∃ x ∈ xs, canonD x = canonD w
    · rw [ite_eq_left h, ite_eq_left (he.mp h)]; exact tr_set_of_classEq hfo het hx hy hc
    · rw [ite_eq_right h, ite_eq_right (fun h' => h (he.mpr h'))]
      refine tr_set_of_classEq hfo het ?_ ?_ (classEq_cons hc (tr_fo hww hT))
      · intro z hz; rcases List.mem_cons.mp hz with rfl | hz
        · exact hw
        · exact hx z hz
      · intro z hz; rcases List.mem_cons.mp hz with rfl | hz
        · exact hw'
        · exact hy z hz
  · exact er_mono (rr_set_insert hO (tr_hv hO hM _) (tr_hc _) (tr_set_elems hfo huu) hww)
      fun _ _ h => tr_set_with hfo huu h

theorem er_set_insert_all (hM : CallMono O P) {T : Ty} {u u' w w' : Value} (huu : TR O P (.SetType T) u u')
    (hww : TR O P (.SetType T) w w') :
    ER (TSetRel O P T u u')
      (set_insert_all O P n (set_elems u) (set_elems w))
      (fun m => set_insert_all O P m (set_elems u') (set_elems w')) := by
  by_cases hfo : foI P (.SetType T)
  · obtain ⟨t, t', xs, xs', rfl, rfl, het, hx, hx', hcx⟩ := tr_set_fo hfo huu
    obtain ⟨t2, t2', ys, ys', rfl, rfl, -, hy, hy', hcy⟩ := tr_set_fo hfo hww
    have hT := foI_set hfo
    intro r hr
    simp only [set_elems] at hr ⊢
    obtain ⟨r1, h1, hv1, hc1⟩ := set_insert_all_fo hO hT (n := n) hx hy
    rw [h1] at hr; cases hr
    obtain ⟨r2, h2, hv2, hc2⟩ := set_insert_all_fo hO hT (n := n) hx' hy'
    refine ⟨0, r2, ?_, fun m _ => ?_⟩
    · simp only [TSetRel, set_with]
      exact tr_set_of_classEq hfo het hv1 hv2 (classEq_insert_all hcx hcy hc1 hc2)
    · rw [set_insert_all_fuel hO hT (n := n) hx' hy', h2]
  · exact er_mono (rr_set_insert_all hO (tr_hv hO hM _) (tr_hc _) (tr_set_elems hfo huu)
      (tr_set_elems hfo hww)) fun _ _ h => tr_set_with hfo huu h

theorem er_set_filter (hM : CallMono O P) (keep : Bool) {T : Ty} {u u' w w' : Value} (huu : TR O P (.SetType T) u u')
    (hww : TR O P (.SetType T) w w') :
    ER (TSetRel O P T u u')
      (set_filter O P n (set_elems u) (set_elems w) keep)
      (fun m => set_filter O P m (set_elems u') (set_elems w') keep) := by
  by_cases hfo : foI P (.SetType T)
  · obtain ⟨t, t', xs, xs', rfl, rfl, het, hx, hx', hcx⟩ := tr_set_fo hfo huu
    obtain ⟨t2, t2', ys, ys', rfl, rfl, -, hy, hy', hcy⟩ := tr_set_fo hfo hww
    have hT := foI_set hfo
    intro r hr
    simp only [set_elems] at hr ⊢
    rw [set_filter_fo hO hT keep hy hx] at hr; cases hr
    refine ⟨0, _, ?_, fun m _ => by rw [set_filter_fo hO hT keep hy' hx']⟩
    simp only [TSetRel, set_with]
    exact tr_set_of_classEq hfo het (fun z hz => hx z (List.mem_filter.mp hz).1)
      (fun z hz => hx' z (List.mem_filter.mp hz).1) (classEq_filter keep hcx hcy)
  · exact er_mono (rr_set_filter hO (tr_hv hO hM _) keep (tr_set_elems hfo hww)
      (tr_set_elems hfo huu)) fun _ _ h => tr_set_with hfo huu h

end

section
variable {O : Oracle} {P : Program}

/-- Maps related at a first-order type have the same entries of each class of keys. -/
theorem tr_map_fo {K V kt vt : Ty} {xs : List MapEntry} {d u' : Value} (hT : foI P (.MapType K V))
    (h : TR O P (.MapType K V) (.MapV kt vt xs d) u') :
    ∃ kt' vt' ys d', u' = .MapV kt' vt' ys d' ∧ erase kt = erase kt' ∧ erase vt = erase vt' ∧
      (∀ e ∈ xs, valTy (pCs P) (pSs P) K (entryKey e) = true ∧ valTy (pCs P) (pSs P) V (entryVal e) = true) ∧
      (∀ e ∈ ys, valTy (pCs P) (pSs P) K (entryKey e) = true ∧ valTy (pCs P) (pSs P) V (entryVal e) = true) ∧
      valTy (pCs P) (pSs P) V d = true ∧ valTy (pCs P) (pSs P) V d' = true ∧
      MapClassEq (canonP d) xs ys ∧ canonP d = canonP d' := by
  have ha := tr_valTy h
  have hb := tr_valTy_r h
  have hc := tr_fo h hT
  cases u' <;> simp only [valTy, baseV, Bool.false_eq_true] at hb
  simp only [valTy, Bool.and_eq_true] at ha hb
  obtain ⟨hek, het, hce, hd⟩ := canonP_map_iff.mp hc
  exact ⟨_, _, _, _, rfl, hek, het, valMap_iff.mp ha.1, valMap_iff.mp hb.1, ha.2, hb.2, hce, hd⟩

theorem foI_map {K V : Ty} (h : foI P (.MapType K V)) :
    foTy (pSs P) (foSorts (pCs P) (pSs P)) K = true ∧ foTy (pSs P) (foSorts (pCs P) (pSs P)) V = true := by
  simpa only [foI, foTy, Bool.and_eq_true] using h

theorem valTy_lookup {V : Ty} {es : List MapEntry} {d : Value} (κ : Int)
    (hes : ∀ e ∈ es, valTy (pCs P) (pSs P) V (entryVal e) = true) (hd : valTy (pCs P) (pSs P) V d = true) :
    valTy (pCs P) (pSs P) V (((clsE κ es).head?.map entryVal).getD d) = true := by
  cases h : (clsE κ es).head? with
  | none => exact hd
  | some e =>
    have hm : e ∈ clsE κ es := List.mem_of_mem_head? h
    exact hes e (List.mem_filter.mp hm).1

theorem trm_tail {K V : Ty} {l l' : List MapEntry} (h : TRM O P K V l l') : TRM O P K V l.tail l'.tail := by
  cases h with
  | nil => exact .nil
  | cons _ _ t => exact t

theorem map_keys_valTy {K V kt vt : Ty} {xs : List MapEntry} {d u' : Value}
    (h : TR O P (.MapType K V) (.MapV kt vt xs d) u') :
    (∀ e ∈ xs, valTy (pCs P) (pSs P) K (entryKey e) = true) ∧
      ∀ ys d' kt' vt', u' = .MapV kt' vt' ys d' → ∀ e ∈ ys, valTy (pCs P) (pSs P) K (entryKey e) = true := by
  have ha := tr_valTy h
  have hb := tr_valTy_r h
  simp only [valTy, Bool.and_eq_true] at ha
  refine ⟨fun e he => (valMap_iff.mp ha.1 e he).1, fun ys d' kt' vt' hu e he => ?_⟩
  subst hu
  simp only [valTy, Bool.and_eq_true] at hb
  exact (valMap_iff.mp hb.1 e he).1

variable (hO : O.SoundRest) {n : Int}
include hO

theorem er_map_get (hM : CallMono O P) {K V kt vt : Ty} {xs : List MapEntry} {d u' k k' : Value}
    (huu : TR O P (.MapType K V) (.MapV kt vt xs d) u') (hkk : TR O P K k k') :
    ∃ kt' vt' ys d', u' = .MapV kt' vt' ys d' ∧
      ER (TR O P V) (O.map_get P n xs k d) (fun m => O.map_get P m ys k' d') := by
  by_cases hfo : foI P (.MapType K V)
  · obtain ⟨_, _, ys, d', rfl, -, -, hx, hy, hd, hd', hc, hdd⟩ := tr_map_fo hfo huu
    obtain ⟨hK, hV⟩ := foI_map hfo
    refine ⟨_, _, ys, d', rfl, fun r hr => ?_⟩
    rw [map_get_fo hO hK (tr_valTy hkk) fun e he => (hx e he).1] at hr; cases hr
    refine ⟨0, _, ?_, fun m _ => by dsimp only; rw [map_get_fo hO hK (tr_valTy_r hkk) fun e he => (hy e he).1]⟩
    rw [← eqKey_of_canonP (tr_fo hkk hK)]
    exact .perm hV (valTy_lookup _ (fun e he => (hx e he).2) hd) (valTy_lookup _ (fun e he => (hy e he).2) hd')
      (lookup_mapClassEq hc _ hdd)
  by_cases hK : foTy (pSs P) (foSorts (pCs P) (pSs P)) K = true
  · obtain ⟨ys, d', rfl, hX, hd⟩ := tr_map_cls hK hfo huu
    have hvx := (map_keys_valTy huu).1
    have hvy := (map_keys_valTy huu).2 _ _ _ _ rfl
    refine ⟨_, _, ys, d', rfl, fun r hr => ?_⟩
    rw [map_get_fo hO hK (tr_valTy hkk) hvx] at hr; cases hr
    refine ⟨0, _, ?_, fun m _ => by dsimp only; rw [map_get_fo hO hK (tr_valTy_r hkk) hvy]⟩
    rw [← eqKey_of_canonP (tr_fo hkk hK)]
    exact lookupK_rel (hX _) hd
  · obtain ⟨_, _, _, ys, _, d', h0, rfl, hys, hd⟩ := tr_map_inv hK huu
    cases h0
    exact ⟨_, _, ys, d', rfl, rr_map_get' hO (tr_hv hO hM _) hys hkk hd⟩

theorem er_map_put (hM : CallMono O P) {K V kt vt : Ty} {xs : List MapEntry} {d u' k k' w w' : Value}
    (huu : TR O P (.MapType K V) (.MapV kt vt xs d) u') (hkk : TR O P K k k') (hww : TR O P V w w') :
    ∃ kt' vt' ys d', u' = .MapV kt' vt' ys d' ∧
      ER (TMapRel O P K V kt vt kt' vt' d d')
        (map_put O P n xs k w) (fun m => map_put O P m ys k' w') := by
  by_cases hfo : foI P (.MapType K V)
  · obtain ⟨_, _, ys, d', rfl, hek, het, hx, hy, hd, hd', hc, hdd⟩ := tr_map_fo hfo huu
    obtain ⟨hK, hV⟩ := foI_map hfo
    have hk := tr_valTy hkk
    have hk' := tr_valTy_r hkk
    obtain ⟨r, hr, hrs, hrc⟩ := map_remove_fo hO hK (n := n) hk fun e he => (hx e he).1
    obtain ⟨r', hr', hrs', hrc'⟩ := map_remove_fo hO hK (n := n) hk' fun e he => (hy e he).1
    refine ⟨_, _, ys, d', rfl, fun z hz => ?_⟩
    rw [map_put, hr] at hz; cases hz
    refine ⟨0, _, ?_, fun m _ => by
      dsimp only; rw [map_put, map_remove_fuel hO hK (n := n) hk' fun e he => (hy e he).1, hr']⟩
    have hval : ∀ {l l' : List MapEntry} {a b : Value}, l.Sublist l' →
        (∀ e ∈ l', valTy (pCs P) (pSs P) K (entryKey e) = true ∧ valTy (pCs P) (pSs P) V (entryVal e) = true) →
        valTy (pCs P) (pSs P) K a = true → valTy (pCs P) (pSs P) V b = true →
        valMap (pCs P) (pSs P) K V (.MapEntry a b :: l) = true := by
      intro l l' a b hs hl ha hb
      refine valMap_iff.mpr fun e he => ?_
      rcases List.mem_cons.mp he with rfl | he
      · exact ⟨ha, hb⟩
      · exact hl e (hs.subset he)
    refine .perm hfo ?_ ?_ (canonP_map_iff.mpr ⟨hek, het, ?_, hdd⟩)
    · simp only [valTy, Bool.and_eq_true]; exact ⟨hval hrs hx hk (tr_valTy hww), hd⟩
    · simp only [valTy, Bool.and_eq_true]; exact ⟨hval hrs' hy hk' (tr_valTy_r hww), hd'⟩
    · obtain ⟨hrm, hrx⟩ := mapClassEq_remove hc (eqKey_of_canonP (tr_fo hkk hK)) hrc hrc'
      exact mapClassEq_cons hrm hrx (tr_fo hkk hK) (tr_fo hww hV)
  by_cases hK : foTy (pSs P) (foSorts (pCs P) (pSs P)) K = true
  · obtain ⟨ys, d', rfl, hX, hd⟩ := tr_map_cls hK hfo huu
    have hvx := (map_keys_valTy huu).1
    have hvy := (map_keys_valTy huu).2 _ _ _ _ rfl
    have hk := tr_valTy hkk
    have hk' := tr_valTy_r hkk
    have hke := eqKey_of_canonP (tr_fo hkk hK)
    obtain ⟨r, hr, -, hrc⟩ := map_remove_fo hO hK (n := n) hk hvx
    obtain ⟨r', hr', -, hrc'⟩ := map_remove_fo hO hK (n := n) hk' hvy
    refine ⟨_, _, ys, d', rfl, fun z hz => ?_⟩
    rw [map_put, hr] at hz; cases hz
    refine ⟨0, _, ?_, fun m _ => by
      dsimp only; rw [map_put, map_remove_fuel hO hK (n := n) hk' hvy, hr']⟩
    unfold TMapRel
    refine .mapS hK (fun κ => ?_) hd
    by_cases hκ : eqKey k = κ
    · subst hκ
      have e1 : clsE (eqKey k) (.MapEntry k w :: r) = .MapEntry k w :: clsE (eqKey k) r := by
        simp [clsE, entryKey]
      have e2 : clsE (eqKey k) (.MapEntry k' w' :: r') = .MapEntry k' w' :: clsE (eqKey k) r' := by
        simp [clsE, entryKey, hke]
      rw [e1, e2, hrc, hrc', ite_eq_left rfl, ite_eq_left hke]
      exact .cons hkk hww (trm_tail (hX _))
    · have e1 : clsE κ (.MapEntry k w :: r) = clsE κ r := by
        simp [clsE, entryKey, hκ]
      have e2 : clsE κ (.MapEntry k' w' :: r') = clsE κ r' := by
        simp [clsE, entryKey, ← hke, hκ]
      rw [e1, e2, hrc, hrc', ite_eq_right (Ne.symm hκ), ite_eq_right (by rw [← hke]; exact Ne.symm hκ)]
      exact hX κ
  · obtain ⟨_, _, _, ys, _, d', h0, rfl, hys, hd⟩ := tr_map_inv hK huu
    cases h0
    exact ⟨_, _, ys, d', rfl, er_mono (rr_map_put (tr_hv hO hM _) hys hkk hww)
      fun _ _ h => .map (rm_trm h) hd⟩

end

section
variable {O : Oracle} {P : Program} (hO : O.SoundRest) {n : Int}
include hO

/-- Merges of maps of first-order types, under related masks, give related maps. -/
theorem merge_fo {K V kt1 vt1 kt2 vt2 : Ty} (hfm : foI P (.MapType K V)) {u u' d1 d2 m1' m2' : Value}
    {xs ys : List MapEntry} (huu : TR O P (.SetType K) u u')
    (h1 : TR O P (.MapType K V) (.MapV kt1 vt1 xs d1) m1')
    (h2 : TR O P (.MapType K V) (.MapV kt2 vt2 ys d2) m2') :
    ∃ kt1' vt1' kt2' vt2' xs' d1' ys' d2' R R' zs zs', m1' = .MapV kt1' vt1' xs' d1' ∧
      m2' = .MapV kt2' vt2' ys' d2' ∧
      map_without O P n ys (set_elems u) = .Ok R ∧ map_take O P n R (set_elems u) xs d1 = .Ok zs ∧
      (∀ m, map_without O P m ys' (set_elems u') = .Ok R') ∧
      (∀ m, map_take O P m R' (set_elems u') xs' d1' = .Ok zs') ∧
      TR O P (.MapType K V) (.MapV kt2 vt2 zs d2) (.MapV kt2' vt2' zs' d2') := by
  obtain ⟨hK, hV⟩ := foI_map hfm
  have hfs : foI P (.SetType K) := by simpa only [foI, foTy] using hK
  obtain ⟨t, t', ks, ks', rfl, rfl, -, hks, hks', hck⟩ := tr_set_fo hfs huu
  obtain ⟨_, _, xs', d1', rfl, -, -, hx, hx', hd1, hd1', hc1, hdd1⟩ := tr_map_fo hfm h1
  obtain ⟨_, _, ys', d2', rfl, hek2, het2, hy, hy', hd2, hd2', hc2, hdd2⟩ := tr_map_fo hfm h2
  simp only [set_elems]
  have hw : ∀ {l : List MapEntry} {ks : List Value},
      (∀ e ∈ l, valTy (pCs P) (pSs P) K (entryKey e) = true ∧ valTy (pCs P) (pSs P) V (entryVal e) = true) →
      ∀ e ∈ withoutC ks l, valTy (pCs P) (pSs P) K (entryKey e) = true ∧
        valTy (pCs P) (pSs P) V (entryVal e) = true :=
    fun hl e he => hl e (List.mem_filter.mp he).1
  obtain ⟨r, hr, hrm, hrc⟩ := map_take_fo hO hK (n := n) (d := d1) (fun e he => (hx e he).1) hks
    (fun e he => (hw hy e he).1)
  obtain ⟨r', hr', hrm', hrc'⟩ := map_take_fo hO hK (n := n) (d := d1') (fun e he => (hx' e he).1) hks'
    (fun e he => (hw hy' e he).1)
  have hval : ∀ {l : List MapEntry} {ks : List Value} {xs r : List MapEntry} {d δ : Value},
      (∀ e ∈ l, valTy (pCs P) (pSs P) K (entryKey e) = true ∧ valTy (pCs P) (pSs P) V (entryVal e) = true) →
      (∀ k ∈ ks, valTy (pCs P) (pSs P) K k = true) →
      (∀ e ∈ xs, valTy (pCs P) (pSs P) K (entryKey e) = true ∧ valTy (pCs P) (pSs P) V (entryVal e) = true) →
      valTy (pCs P) (pSs P) V d = true → valTy (pCs P) (pSs P) V δ = true →
      (∀ e ∈ r, e ∈ withoutC ks l ∨ ∃ k ∈ ks, e = .MapEntry k (lookupK (eqKey k) xs d)) →
      ∀ {k t : Ty}, valTy (pCs P) (pSs P) (.MapType K V) (.MapV k t r δ) = true := by
    intro l ks xs r d δ hl hks hxs hd hδ hm
    simp only [valTy, Bool.and_eq_true]
    refine ⟨valMap_iff.mpr fun e he => ?_, hδ⟩
    rcases hm e he with he | ⟨k, hk, rfl⟩
    · exact hw hl e he
    · exact ⟨hks k hk, valTy_lookup _ (fun e he => (hxs e he).2) hd⟩
  refine ⟨_, _, _, _, xs', d1', ys', d2', _, _, r, r', rfl, rfl, map_without_fo hO hK hks (fun e he => (hy e he).1), hr,
    fun m => map_without_fo hO hK hks' (fun e he => (hy' e he).1),
    fun m => by rw [map_take_fuel hO hK (n := n) (fun e he => (hx' e he).1) hks'
      (fun e he => (hw hy' e he).1), hr'], ?_⟩
  exact .perm hfm (hval hy hks hx hd1 hd2 hrm) (hval hy' hks' hx' hd1' hd2' hrm')
    (canonP_map_iff.mpr ⟨hek2, het2, mapClassEq_take hc1 hdd1 hck (mapClassEq_without hc2 hck) hrc hrc', hdd2⟩)

end

section
variable {O : Oracle} {P : Program}

theorem forall2_perm {K : Ty} (hK : foTy (pSs P) (foSorts (pCs P) (pSs P)) K = true) :
    ∀ {l1 l2 : List Value}, List.Forall₂ (fun x y => canonP x = canonP y) l1 l2 →
      (∀ x ∈ l1, valTy (pCs P) (pSs P) K x = true) → (∀ x ∈ l2, valTy (pCs P) (pSs P) K x = true) →
      List.Forall₂ (TR O P K) l1 l2
  | [], [], .nil, _, _ => .nil
  | _ :: _, _ :: _, .cons hh t, hv1, hv2 =>
    .cons (.perm hK (hv1 _ List.mem_cons_self) (hv2 _ List.mem_cons_self) hh)
      (forall2_perm hK t (fun x hx => hv1 x (List.mem_cons_of_mem _ hx))
        (fun x hx => hv2 x (List.mem_cons_of_mem _ hx)))

theorem trm_takeK {K V : Ty} {κ : Int} {xs xs' : List MapEntry} {d d' : Value}
    (hl : TR O P V (lookupK κ xs d) (lookupK κ xs' d')) :
    ∀ {ks ks' : List Value} {A A' : List MapEntry}, List.Forall₂ (TR O P K) ks ks' → TRM O P K V A A' →
      TRM O P K V (takeK κ xs d A ks) (takeK κ xs' d' A' ks')
  | [], [], _, _, .nil, hA => hA
  | _ :: _, _ :: _, _, _, .cons hk t, hA => by
    simp only [takeK]
    exact trm_takeK hl t (.cons hk hl (trm_tail hA))

variable (hO : O.SoundRest) {n : Int}
include hO

/-- Merges of maps of first-order keys and other values, under related masks, give maps related
class by class. -/
theorem merge_cls {K V kt1 vt1 kt2 vt2 : Ty} (hK : foTy (pSs P) (foSorts (pCs P) (pSs P)) K = true)
    (hfm : ¬ foI P (.MapType K V)) {u u' d1 d2 m1' m2' : Value}
    {xs ys : List MapEntry} (huu : TR O P (.SetType K) u u')
    (h1 : TR O P (.MapType K V) (.MapV kt1 vt1 xs d1) m1')
    (h2 : TR O P (.MapType K V) (.MapV kt2 vt2 ys d2) m2') :
    ∃ kt1' vt1' kt2' vt2' xs' d1' ys' d2' R R' zs zs', m1' = .MapV kt1' vt1' xs' d1' ∧
      m2' = .MapV kt2' vt2' ys' d2' ∧
      map_without O P n ys (set_elems u) = .Ok R ∧ map_take O P n R (set_elems u) xs d1 = .Ok zs ∧
      (∀ m, map_without O P m ys' (set_elems u') = .Ok R') ∧
      (∀ m, map_take O P m R' (set_elems u') xs' d1' = .Ok zs') ∧
      TR O P (.MapType K V) (.MapV kt2 vt2 zs d2) (.MapV kt2' vt2' zs' d2') := by
  have hfs : foI P (.SetType K) := by simpa only [foI, foTy] using hK
  obtain ⟨t, t', ks, ks', rfl, rfl, -, hks, hks', hck⟩ := tr_set_fo hfs huu
  obtain ⟨xs', d1', rfl, hX, hd1⟩ := tr_map_cls hK hfm h1
  obtain ⟨ys', d2', rfl, hY, hd2⟩ := tr_map_cls hK hfm h2
  have hvx := (map_keys_valTy h1).1
  have hvx' := (map_keys_valTy h1).2 _ _ _ _ rfl
  have hvy := (map_keys_valTy h2).1
  have hvy' := (map_keys_valTy h2).2 _ _ _ _ rfl
  simp only [set_elems]
  have hw : ∀ {l : List MapEntry} {ks : List Value},
      (∀ e ∈ l, valTy (pCs P) (pSs P) K (entryKey e) = true) →
      ∀ e ∈ withoutC ks l, valTy (pCs P) (pSs P) K (entryKey e) = true :=
    fun hl e he => hl e (List.mem_filter.mp he).1
  obtain ⟨r, hr, -, hrc⟩ := map_take_fo hO hK (n := n) (d := d1) hvx hks (hw hvy)
  obtain ⟨r', hr', -, hrc'⟩ := map_take_fo hO hK (n := n) (d := d1') hvx' hks' (hw hvy')
  refine ⟨_, _, _, _, xs', d1', ys', d2', _, _, r, r', rfl, rfl, map_without_fo hO hK hks hvy, hr,
    fun m => map_without_fo hO hK hks' hvy',
    fun m => by rw [map_take_fuel hO hK (n := n) hvx' hks' (hw hvy'), hr'], ?_⟩
  refine .mapS hK (fun κ => ?_) hd2
  rw [hrc κ, hrc' κ]
  have hcls : List.Forall₂ (TR O P K) (cls κ ks) (cls κ ks') := by
    exact forall2_perm hK (canonPs_eq_iff.mp (hck κ)) (fun x hx => hks x (mem_cls.mp hx).1)
      (fun x hx => hks' x (mem_cls.mp hx).1)
  refine trm_takeK (lookupK_rel (hX κ) hd1) hcls ?_
  rw [clsE_without, clsE_without]
  by_cases hc : cls κ ks = []
  · rw [ite_eq_left hc, ite_eq_left ((cls_nil_iff hck κ).mp hc)]; exact hY κ
  · rw [ite_eq_right hc, ite_eq_right (fun h' => hc ((cls_nil_iff hck κ).mpr h'))]; exact .nil

end

end Inox.Joined
