module

public import Inox.Joined.SetRel
public import Inox.Joined.Stored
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
# The typed relation is structural

Values related by the typed relation form a structural relation indexed by types
(`structural_tr`): scalars are related to themselves, tuples and data values to values of the same
shape with parts related at the types of the parts, collections element by element, and function
values only to function values. A data value of a sort with a custom equality is related only to
itself (`TR.adt`), and the values compared with it at its type are of its sort, so the custom
equality gives related values the same results. The oracle's equality of values thus gives related
values without functions the same results, at any type (`sr_hv`), and with it the operations of
sets, bags and maps keep the typed relation, from the lemmas of `Joined/RelOracle.lean`: insertion
compares only elements without functions, and the others are of values of the types of `compTy`
(`Joined/CompTy.lean`), which hold none.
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
variable {Ws : Oracle → Prop} {O : Oracle} {P : Program} {l : Leaf}

theorem trl_rli : ∀ {l : Leaf} {Ts : List Ty} {xs ys : List Value}, TRLq Ws P l Ts xs ys → RLi (TRq Ws P l) Ts xs ys
  | _, _, _, _, .nil => .nil
  | _, _, _, _, .cons h t => .cons h (trl_rli t)

theorem tre_rl : ∀ {l : Leaf} {T : Ty} {xs ys : List Value}, TREq Ws P l T xs ys → RL (TRq Ws P l T) xs ys
  | _, _, _, _, .nil => .nil
  | _, _, _, _, .cons h t => .cons h (tre_rl t)
theorem rl_tre : ∀ {l : Leaf} {T : Ty} {xs ys : List Value}, RL (TRq Ws P l T) xs ys → TREq Ws P l T xs ys
  | _, _, _, _, .nil => .nil
  | _, _, _, _, .cons h t => .cons h (rl_tre t)
theorem trb_rb : ∀ {l : Leaf} {T : Ty} {xs ys : List BagEntry}, TRBq Ws P l T xs ys → RB (TRq Ws P l T) xs ys
  | _, _, _, _, .nil => .nil
  | _, _, _, _, .cons h t => .cons h (trb_rb t)
theorem rb_trb : ∀ {l : Leaf} {T : Ty} {xs ys : List BagEntry}, RB (TRq Ws P l T) xs ys → TRBq Ws P l T xs ys
  | _, _, _, _, .nil => .nil
  | _, _, _, _, .cons h t => .cons h (rb_trb t)
theorem trm_rm : ∀ {l : Leaf} {K V : Ty} {xs ys : List MapEntry}, TRMq Ws P l K V xs ys →
    RM (TRq Ws P l K) (TRq Ws P l V) xs ys
  | _, _, _, _, _, .nil => .nil
  | _, _, _, _, _, .cons h hv t => .cons h hv (trm_rm t)
theorem rm_trm : ∀ {l : Leaf} {K V : Ty} {xs ys : List MapEntry}, RM (TRq Ws P l K) (TRq Ws P l V) xs ys →
    TRMq Ws P l K V xs ys
  | _, _, _, _, _, .nil => .nil
  | _, _, _, _, _, .cons h hv t => .cons h hv (rm_trm t)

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
class by key class, and of sets of comparable elements, which it may match in any order. -/
def mcI (P : Program) (i : Ty) : Prop :=
  (∃ K V, unrefTy i = .MapType K V ∧ foTy (pSs P) (foSorts (pCs P) (pSs P)) K = true) ∨
    ∃ T, unrefTy i = .SetType T ∧ CmpP P T


theorem tr_leaf : ∀ {l : Leaf} {i : Ty} {a w : Value}, ¬ foI P i → TRq Ws P l i a w → leafV a = true → w = a
  | _, _, _, _, _, .base _, _ => rfl
  | _, _, _, _, hn, .refine h, hl => tr_leaf (by simpa only [foI, foTy] using hn) h hl
  | _, _, _, _, hn, .perm hT _ _ _, _ => absurd hT hn
  | _, _, _, _, _, .fo _ _ _ _ _ _ _ _ _ hf _, hl => by obtain ⟨_, _, _, rfl⟩ := hf; simp [leafV] at hl
  | _, _, _, _, _, .comp _ _ hf _, hl => by obtain ⟨_, _, _, rfl⟩ := hf; simp [leafV] at hl
  | _, _, _, _, _, .sem _ hf _, hl => by obtain ⟨_, _, _, rfl⟩ := hf; simp [leafV] at hl
  | _, _, _, _, _, .tuple _, hl | _, _, _, _, _, .adt .., hl | _, _, _, _, _, .prop (hsd := _) .., hl
  | _, _, _, _, _, .set _ _, hl | _, _, _, _, _, .setS .., hl | _, _, _, _, _, .bag (hsd := _) _, hl | _, _, _, _, _, .map .., hl
  | _, _, _, _, _, .clo (hsd := _) .., hl => by simp [leafV] at hl

theorem tr_tupleS : ∀ {l : Leaf} {i : Ty} {xs : List Value} {w : Value}, ¬ foI P i → TRq Ws P l i (.TupleV xs) w →
    ∃ ys, w = .TupleV ys ∧ RLi (TRq Ws P l) (tupI i) xs ys
  | _, _, _, _, _, .base h => by simp [baseV] at h
  | _, _, _, _, _, .tuple h => ⟨_, rfl, by simp only [tupI]; exact trl_rli h⟩
  | _, _, _, _, _, .fo _ _ _ _ _ _ _ _ _ hf _ => by obtain ⟨_, _, _, hf⟩ := hf; cases hf
  | _, _, _, _, _, .comp _ _ hf _ => by obtain ⟨_, _, _, hf⟩ := hf; cases hf
  | _, _, _, _, _, .sem _ hf _ => by obtain ⟨_, _, _, hf⟩ := hf; cases hf
  | _, _, _, _, hn, .refine h => by simp only [tupI]; exact tr_tupleS (by simpa only [foI, foTy] using hn) h
  | _, _, _, _, hn, .perm hT _ _ _ => absurd hT hn

theorem tr_setS : ∀ {l : Leaf} {i : Ty} {t : Ty} {xs : List Value} {w : Value}, ¬ foI P i → ¬ mcI P i →
    TRq Ws P l i (.SetV t xs) w → ∃ ys, w = .SetV t ys ∧ RL (TRq Ws P l (elI i)) xs ys
  | _, _, _, _, _, _, _, .base h => by simp [baseV] at h
  | _, _, _, _, _, _, _, .set h _ => ⟨_, rfl, by simp only [elI]; exact tre_rl h⟩
  | _, _, _, _, _, _, _, .fo _ _ _ _ _ _ _ _ _ hf _ => by obtain ⟨_, _, _, hf⟩ := hf; cases hf
  | _, _, _, _, _, _, _, .comp _ _ hf _ => by obtain ⟨_, _, _, hf⟩ := hf; cases hf
  | _, _, _, _, _, _, _, .sem _ hf _ => by obtain ⟨_, _, _, hf⟩ := hf; cases hf
  | _, _, _, _, _, hn, hm, .refine h => by
    simp only [elI]
    exact tr_setS (by simpa only [foI, foTy] using hn) (by simpa only [mcI, unrefTy] using hm) h
  | _, _, _, _, _, hn, _, .perm hT _ _ _ => absurd hT hn
  | _, _, _, _, _, _, hm, .setS hT _ _ _ _ _ => absurd (.inr ⟨_, rfl, hT⟩) hm

theorem tr_bagS : ∀ {l : Leaf} {i : Ty} {t : Ty} {xs : List BagEntry} {w : Value}, ¬ foI P i → TRq Ws P l i (.BagV t xs) w →
    ∃ ys, w = .BagV t ys ∧ RB (TRq Ws P l (elI i)) xs ys
  | _, _, _, _, _, _, .base h => by simp [baseV] at h
  | _, _, _, _, _, _, .bag (hsd := _) h => ⟨_, rfl, by simp only [elI]; exact trb_rb h⟩
  | _, _, _, _, _, _, .fo _ _ _ _ _ _ _ _ _ hf _ => by obtain ⟨_, _, _, hf⟩ := hf; cases hf
  | _, _, _, _, _, _, .comp _ _ hf _ => by obtain ⟨_, _, _, hf⟩ := hf; cases hf
  | _, _, _, _, _, _, .sem _ hf _ => by obtain ⟨_, _, _, hf⟩ := hf; cases hf
  | _, _, _, _, _, hn, .refine h => by simp only [elI]; exact tr_bagS (by simpa only [foI, foTy] using hn) h
  | _, _, _, _, _, hn, .perm hT _ _ _ => absurd hT hn

theorem tr_mapS : ∀ {l : Leaf} {i : Ty} {k t : Ty} {xs : List MapEntry} {d w : Value},
    ¬ foI P i → ¬ mcI P i → TRq Ws P l i (.MapV k t xs d) w →
    ∃ ys d', w = .MapV k t ys d' ∧ RM (TRq Ws P l (keyI i)) (TRq Ws P l (valI i)) xs ys ∧
      TRq Ws P l (valI i) d d'
  | _, _, _, _, _, _, _, _, _, .base h => by simp [baseV] at h
  | _, _, _, _, _, _, _, _, _, .map h hd _ => ⟨_, _, rfl, by simp only [keyI, valI]; exact trm_rm h,
      by simp only [valI]; exact hd⟩
  | _, _, _, _, _, _, _, _, _, .fo _ _ _ _ _ _ _ _ _ hf _ => by obtain ⟨_, _, _, hf⟩ := hf; cases hf
  | _, _, _, _, _, _, _, _, _, .comp _ _ hf _ => by obtain ⟨_, _, _, hf⟩ := hf; cases hf
  | _, _, _, _, _, _, _, _, _, .sem _ hf _ => by obtain ⟨_, _, _, hf⟩ := hf; cases hf
  | _, _, _, _, _, _, _, hn, hm, .refine h => by
    simp only [keyI, valI]
    exact tr_mapS (by simpa only [foI, foTy] using hn) (by simpa only [mcI, unrefTy] using hm) h
  | _, _, _, _, _, _, _, hn, _, .perm hT _ _ _ => absurd hT hn
  | _, _, _, _, _, _, _, _, hm, .mapS hK _ _ _ => absurd (.inl ⟨_, _, rfl, hK⟩) hm

theorem tr_adtS : ∀ {l : Leaf} {i : Ty} {c : Id} {tps : List Ty} {xs : List Value} {w : Value},
    ¬ foI P i → TRq Ws P l i (.ADTV c tps xs) w → ∃ ys, w = .ADTV c tps ys ∧ RLi (TRq Ws P l) (adtI P i c) xs ys
  | _, _, _, _, _, _, _, .base h => by simp [baseV] at h
  | _, _, _, _, _, _, _, .adt hF h _ _ => ⟨_, rfl, by simp only [adtI, hF, Option.getD_some]; exact trl_rli h⟩
  | _, _, _, _, _, _, _, .fo _ _ _ _ _ _ _ _ _ hf _ => by obtain ⟨_, _, _, hf⟩ := hf; cases hf
  | _, _, _, _, _, _, _, .comp _ _ hf _ => by obtain ⟨_, _, _, hf⟩ := hf; cases hf
  | _, _, _, _, _, _, _, .sem _ hf _ => by obtain ⟨_, _, _, hf⟩ := hf; cases hf
  | _, _, _, _, _, _, hn, .refine h => by simp only [adtI]; exact tr_adtS (by simpa only [foI, foTy] using hn) h
  | _, _, _, _, _, _, hn, .perm hT _ _ _ => absurd hT hn

theorem rl_sr {T : Ty} : ∀ {xs ys : List Value}, RL (TRq Ws P l T) xs ys →
    any_contains_function xs = false → RL (SR Ws P l T) xs ys
  | _, _, .nil, _ => .nil
  | _, _, .cons h t, hc => by
    simp only [any_contains_function, Bool.or_eq_false_iff] at hc
    exact .cons ⟨h, hc.1⟩ (rl_sr t hc.2)

theorem rli_sr : ∀ {l : Leaf} {Ts : List Ty} {xs ys : List Value}, RLi (TRq Ws P l) Ts xs ys →
    any_contains_function xs = false → RLi (SR Ws P l) Ts xs ys
  | _, _, _, _, .nil, _ => .nil
  | _, _, _, _, .cons h t, hc => by
    simp only [any_contains_function, Bool.or_eq_false_iff] at hc
    exact .cons ⟨h, hc.1⟩ (rli_sr t hc.2)

theorem rb_sr {T : Ty} : ∀ {xs ys : List BagEntry}, RB (TRq Ws P l T) xs ys →
    any_contains_function_bag xs = false → RB (SR Ws P l T) xs ys
  | _, _, .nil, _ => .nil
  | _, _, .cons h t, hc => by
    simp only [any_contains_function_bag, Bool.or_eq_false_iff] at hc
    exact .cons ⟨h, hc.1⟩ (rb_sr t hc.2)

theorem rm_sr {K V : Ty} : ∀ {xs ys : List MapEntry}, RM (TRq Ws P l K) (TRq Ws P l V) xs ys →
    any_contains_function_map xs = false → RM (SR Ws P l K) (SR Ws P l V) xs ys
  | _, _, .nil, _ => .nil
  | _, _, .cons h hv t, hc => by
    simp only [any_contains_function_map, Bool.or_eq_false_iff] at hc
    exact .cons ⟨h, hc.1.1⟩ ⟨hv, hc.1.2⟩ (rm_sr t hc.2)

/-- So is the typed relation of values without functions. -/
theorem structural_sr : Structural (SR Ws P l) (foI P) (mcI P) tupI elI keyI valI (adtI P) where
  leaf hn h := tr_leaf hn h.1
  tuple hn h := by
    obtain ⟨ys, rfl, hr⟩ := tr_tupleS hn h.1
    exact ⟨ys, rfl, rli_sr hr (by simpa only [contains_function] using h.2)⟩
  set hn hm h := by
    obtain ⟨ys, rfl, hr⟩ := tr_setS hn hm h.1
    exact ⟨ys, rfl, rl_sr hr (by simpa only [contains_function] using h.2)⟩
  bag hn h := by
    obtain ⟨ys, rfl, hr⟩ := tr_bagS hn h.1
    exact ⟨ys, rfl, rb_sr hr (by simpa only [contains_function] using h.2)⟩
  map hn hm h := by
    obtain ⟨ys, d', rfl, hr, hd⟩ := tr_mapS hn hm h.1
    have hc := h.2
    simp only [contains_function, Bool.or_eq_false_iff] at hc
    exact ⟨ys, d', rfl, rm_sr hr hc.1, hd, hc.2⟩
  adt hn h := by
    obtain ⟨ys, rfl, hr⟩ := tr_adtS hn h.1
    exact ⟨ys, rfl, rli_sr hr (by simpa only [contains_function] using h.2)⟩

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
theorem tr_eq_sortEqU : ∀ {l : Leaf} {T : Ty} {a b : Value} {s : Id} {tps : List Ty}, TRq Ws P l T a b →
    unrefTy T = .ADTType s tps → sortEq (pSs P) s = true → b = a
  | _, _, _, _, _, _, .base h, hT, _ => by
    rename_i T0 _
    cases T0 <;> simp_all [baseV]
  | _, _, _, _, _, _, .adt _ _ heq _, hT, hs => by
    simp only [unrefTy, Ty.ADTType.injEq] at hT; obtain ⟨rfl, -⟩ := hT; rw [heq hs]
  | _, _, _, _, _, _, .refine h, hT, hs => tr_eq_sortEqU h (by simpa only [unrefTy] using hT) hs
  | _, _, _, _, _, _, .perm hf _ _ _, hT, hs => by rw [foTy_unref hf hT] at hs; cases hs
  | _, _, _, _, _, _, .tuple _, hT, _ | _, _, _, _, _, _, .fo .., hT, _ | _, _, _, _, _, _, .comp .., hT, _ | _, _, _, _, _, _, .sem .., hT, _ | _, _, _, _, _, _, .prop (hsd := _) .., hT, _
  | _, _, _, _, _, _, .set _ _, hT, _ | _, _, _, _, _, _, .setS .., hT, _ | _, _, _, _, _, _, .bag (hsd := _) _, hT, _ | _, _, _, _, _, _, .map .., hT, _
  | _, _, _, _, _, _, .clo (hsd := _) .., hT, _ => by simp [unrefTy] at hT

theorem tr_eq_sortEq {s : Id} {tps : List Ty} {a b : Value} (h : TRq Ws P l (.ADTType s tps) a b)
    (hs : sortEq (pSs P) s = true) : b = a :=
  tr_eq_sortEqU (s := s) (tps := tps) h rfl hs

/-- A data value of a constructor with a custom equality is related only to itself, at a data
type of its sort. -/
theorem tr_adt_sortEq {f : Id} : ∀ {l : Leaf} {T : Ty} {c : Id} {tps : List Ty} {xs : List Value} {a : Value},
    TRq Ws P l T (.ADTV c tps xs) a → sort_equality P c = some f →
    ∃ s tps', unrefTy T = .ADTType s tps' ∧ sortEq (pSs P) s = true ∧ a = .ADTV c tps xs
  | _, _, _, _, _, _, .base h, _ => by simp [baseV] at h
  | _, _, _, _, _, _, .fo _ _ _ _ _ _ _ _ _ hg _, _ => by obtain ⟨_, _, _, hg⟩ := hg; cases hg
  | _, _, _, _, _, _, .comp _ _ hg _, _ => by obtain ⟨_, _, _, hg⟩ := hg; cases hg
  | _, _, _, _, _, _, .sem _ hg _, _ => by obtain ⟨_, _, _, hg⟩ := hg; cases hg
  | _, _, _, _, _, _, .adt hF _ heq _, hf => by
    have hs := sortEq_of_ctorTys hF hf
    exact ⟨_, _, rfl, hs, by rw [heq hs]⟩
  | _, _, _, _, _, _, .refine h, hf => by
    obtain ⟨s, tps', hT, hs, ha⟩ := tr_adt_sortEq h hf
    exact ⟨s, tps', by simpa only [unrefTy] using hT, hs, ha⟩
  | _, _, _, _, _, _, .perm hT ha _ _, hf => by
    obtain ⟨s, tps, Fs, hu, hF⟩ := valTy_adt_unref ha
    have h2 := foTy_of_unref hT; rw [hu] at h2
    rw [sort_equality_none_of_fo hF h2] at hf; cases hf

/-! ## Maps related key class by key class -/

theorem tr_unrefine {x : Id} {T : Ty} {p : Expr} {a b : Value}
    (h : TRq Ws P l (.RefinementType x T p) a b) : TRq Ws P l T a b := by
  cases h with
  | base h => simp [baseV] at h
  | refine h => exact h
  | perm hT ha hb hc =>
    exact .perm (by simpa only [foTy] using hT) (by rwa [valTy_refine] at ha)
      (by rwa [valTy_refine] at hb) hc

theorem tr_unref : ∀ {T : Ty} {a b : Value}, TRq Ws P l T a b → TRq Ws P l (unrefTy T) a b
  | .RefinementType _ T _, _, _, h => tr_unref (T := T) (tr_unrefine h)
  | .IntegerType, _, _, h | .BooleanType, _, _, h | .UnitType, _, _, h | .CharType, _, _, h
  | .RealType, _, _, h | .StringType, _, _, h | .BVType .., _, _, h | .FPType .., _, _, h
  | .RoundingModeType, _, _, h | .TypeParameter _, _, _, h | .TupleType _, _, _, h
  | .SetType _, _, _, h | .BagType _, _, _, h | .MapType .., _, _, h | .FunctionType .., _, _, h
  | .PropType, _, _, h | .PiType .., _, _, h | .SigmaType .., _, _, h | .ADTType .., _, _, h => h

/-- Entries related at first-order keys are related class by class. -/
theorem trm_cls {K V : Ty} (hK : foTy (pSs P) (foSorts (pCs P) (pSs P)) K = true) :
    ∀ {xs ys : List MapEntry}, TRMq Ws P l K V xs ys → ∀ κ, TRMq Ws P l K V (clsE κ xs) (clsE κ ys)
  | _, _, .nil, κ => by simp only [clsE, List.filter_nil]; exact .nil
  | _, _, .cons (a := a) (b := b) h hv t, κ => by
    have hk : eqKey a = eqKey b := eqKey_eq_iff.mpr (tr_fo h hK)
    have ih := trm_cls hK t κ
    simp only [clsE] at ih ⊢
    by_cases hc : eqKey a = κ
    · rw [List.filter_cons_of_pos (by simp [entryKey, hc]),
        List.filter_cons_of_pos (by simp [entryKey, ← hk, hc])]
      exact .cons h hv ih
    · rw [List.filter_cons_of_neg (by simp [entryKey, hc]),
        List.filter_cons_of_neg (by simp [entryKey, ← hk, hc])]
      exact ih

theorem trm_nil_iff {K V : Ty} {xs ys : List MapEntry} (h : TRMq Ws P l K V xs ys) : xs = [] ↔ ys = [] := by
  cases h <;> simp

theorem lookupK_rel {K V : Ty} {κ : Int} {xs ys : List MapEntry} {d d' : Value}
    (h : TRCq Ws P l K V d d' (clsE κ xs) (clsE κ ys)) (hd : TRq Ws P l V d d') :
    TRq Ws P l V (lookupK κ xs d) (lookupK κ ys d') := by
  unfold lookupK
  generalize clsE κ xs = l1 at h ⊢
  generalize clsE κ ys = l2 at h ⊢
  cases h with
  | same h =>
    cases h with
    | nil => exact hd
    | cons _ hv _ => exact hv
  | left _ _ h | right _ _ h => exact h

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
  exact ⟨_, _, _, _, rfl, valMap_iff.mp h.1.1.1, h.1.1.2⟩

/-- Maps related at a type of first-order keys and other values are related class by class. -/
theorem tr_map_cls {K V kt vt : Ty} {xs : List MapEntry} {d u' : Value}
    (hK : foTy (pSs P) (foSorts (pCs P) (pSs P)) K = true) (hn : ¬ foI P (.MapType K V))
    (h : TRq Ws P l (.MapType K V) (.MapV kt vt xs d) u') :
    ∃ kt' vt' ys d', u' = .MapV kt' vt' ys d' ∧ (∀ κ, TRCq Ws P l K V d d' (clsE κ xs) (clsE κ ys)) ∧
      TRq Ws P l V d d' := by
  cases h with
  | base h => simp [baseV] at h
  | map h hd => exact ⟨_, _, _, _, rfl, fun κ => .same (trm_cls hK h κ), hd⟩
  | mapS _ h hd => exact ⟨_, _, _, _, rfl, h, hd⟩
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
    (HVv : HVr O P (SR Ws P l V) n s) {xs xs' ys ys' : List MapEntry} {d d' e e' : Value}
    (hX : ∀ κ, TRMq Ws P l K V (clsE κ xs) (clsE κ xs')) (hY : ∀ κ, TRMq Ws P l K V (clsE κ ys) (clsE κ ys'))
    (hd : TRq Ws P l V d d') (he : TRq Ws P l V e e')
    (hsx : ∀ x ∈ xs, sizeOf (entryVal x) < s) (hsy : ∀ y ∈ ys, sizeOf (entryVal y) < s)
    (hsd : sizeOf d < s) (hse : sizeOf e < s)
    (hcx : ∀ x ∈ xs, contains_function (entryVal x) = false)
    (hcy : ∀ y ∈ ys, contains_function (entryVal y) = false)
    (hcd : contains_function d = false) (hce : contains_function e = false)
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
  have hcf : ∀ κ (l : List MapEntry) (δ : Value), (∀ x ∈ l, contains_function (entryVal x) = false) →
      contains_function δ = false → contains_function (lookupK κ l δ) = false := fun κ l δ hl hδ => by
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
      ⟨lookupK_rel (.same (hX κ)) hd, hcf κ xs d hcx hcd⟩
      ⟨lookupK_rel (.same (hY κ)) he, hcf κ ys e hcy hce⟩ _ hb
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

/-- At maps of first-order keys and other values, related class by class, and at sets matched in any
order, the equality of values without functions gives eventually the same results, given that of
their parts. -/
theorem sr_mc_hv {i : Ty} (s : Nat) (hn : ¬ foI P i) (hm : mcI P i)
    (ih : ∀ j, HVr O P (SR Ws P l j) n s) : HVr O P (SR Ws P l i) n (s + 1) := by
  rcases hm with ⟨K, V, hu, hK⟩ | ⟨T, hu, hT⟩
  case inr =>
    intro a b a' b' hsa hsb ha hb r hr
    have h1 := tr_unref ha.1; rw [hu] at h1
    have h2 := tr_unref hb.1; rw [hu] at h2
    exact cmp_hv hO (cmpTy_set hT) (s + 1) a b a' b' hsa hsb ⟨h1, ha.2⟩ ⟨h2, hb.2⟩ r hr
  have hnm : ¬ foI P (.MapType K V) := by
    intro h; apply hn
    have := (unref_fo_valTy (cs := pCs P) (ss := pSs P) (E := foSorts (pCs P) (pSs P)) i .UnitV).1
    simp only [foI] at h ⊢; rw [← this, hu]; exact h
  intro a b a' b' hsa hsb ha hb r hr
  obtain ⟨ha, hca⟩ := ha
  obtain ⟨hb, hcb⟩ := hb
  replace ha := tr_unref ha; rw [hu] at ha
  replace hb := tr_unref hb; rw [hu] at hb
  by_cases hV : CmpP P V
  · exact cmp_hv hO (cmpTy_map hK hV) (s + 1) a b a' b' hsa hsb ⟨ha, hca⟩ ⟨hb, hcb⟩ r hr
  obtain ⟨kt, vt, xs, d, rfl, hvx, -⟩ := map_shape (tr_valTy ha)
  obtain ⟨kt2, vt2, ys, e, rfl, hvy, -⟩ := map_shape (tr_valTy hb)
  have hva' := tr_valTy_r ha
  have hvb' := tr_valTy_r hb
  obtain ⟨_, _, xs', d', rfl, hX, hd⟩ := tr_map_cls hK hnm ha
  obtain ⟨_, _, ys', e', rfl, hY, he⟩ := tr_map_cls hK hnm hb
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
  have kx := fun x hx => (hvx x hx).1
  have kx' := fun x hx => (hvx' x hx).1
  have ky := fun x hx => (hvy x hx).1
  have ky' := fun x hx => (hvy' x hx).1
  simp only [contains_function, Bool.or_eq_false_iff, any_no_closure_map_iff] at hca hcb
  have cx : ∀ x ∈ xs, contains_function (entryVal x) = false := fun ⟨_, _⟩ hx => (hca.1 _ _ hx).2
  have cy : ∀ y ∈ ys, contains_function (entryVal y) = false := fun ⟨_, _⟩ hy => (hcb.1 _ _ hy).2
  replace hX : ∀ κ, TRMq Ws P l K V (clsE κ xs) (clsE κ xs') := fun κ => by
    have h := hX κ
    generalize clsE κ xs = l1 at h ⊢
    generalize clsE κ xs' = l2 at h ⊢
    cases h with
    | same h => exact h
    | left h | right h => exact absurd h hV
  replace hY : ∀ κ, TRMq Ws P l K V (clsE κ ys) (clsE κ ys') := fun κ => by
    have h := hY κ
    generalize clsE κ ys = l1 at h ⊢
    generalize clsE κ ys' = l2 at h ⊢
    cases h with
    | same h => exact h
    | left h | right h => exact absurd h hV
  have hkx : ∀ κ, clsE κ xs = [] ↔ clsE κ xs' = [] := fun κ => trm_nil_iff (hX κ)
  have hky : ∀ κ, clsE κ ys = [] ↔ clsE κ ys' = [] := fun κ => trm_nil_iff (hY κ)
  rw [hO.value_eq] at hr; dsimp only at hr
  split at hr
  · rename_i same heq
    refine absorbV (ih V d e d' e' (by omega) (by omega) ⟨hd, hca.2⟩ ⟨he, hcb.2⟩ same heq) ?_
    intro c hc; subst hc
    by_cases hs : same = true
    · subst hs
      rw [dite_eq_left rfl] at hr
      split at hr
      · rename_i l hl
        refine absorbV (se_cls hO hK (ih V) hX hY hd he sx sy (by omega) (by omega) cx cy hca.2 hcb.2 kx kx' ky ky'
          kx kx' hkx l hl) ?_
        intro c hc; subst hc
        by_cases hl2 : l = true
        · subst hl2
          rw [dite_eq_left rfl] at hr
          refine absorbV (se_cls hO hK (ih V) hX hY hd he sx sy (by omega) (by omega) cx cy hca.2 hcb.2 kx kx' ky ky'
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

/-- The equality of values gives related values without functions the same results, at any
type. -/
theorem sr_hv (hM : CallMono O P) (T : Ty) : ∀ s, HVr O P (SR Ws P l T) n s := fun s =>
  rr_value_eq_s hO structural_sr (fun i hi s => cmp_hv hO (cmpTy_of_fo hi) s)
    (fun i s hn hm ih => sr_mc_hv hO s hn hm ih) (fun i f c tps xs d tps2 ys a' b' hf ha hb v hv => by
    obtain ⟨s0, tps0, hT, hs, rfl⟩ := tr_adt_sortEq ha.1 hf
    rw [tr_eq_sortEqU hb.1 hT hs]
    exact ⟨n, fun m hm => (le_value_eq' hO (hM false _ _ hm) _ _).ok hv⟩) s T

omit hO in
theorem tr_hc (T : Ty) : ∀ a b, TRq Ws P l T a b → contains_function a = contains_function b :=
  fun _ _ h => tr_contains_function h

end

section
variable {Ws : Oracle → Prop} {O : Oracle} {P : Program} {l : Leaf}

/-- The comparable types of the program, whose values hold no functions. -/
abbrev CompP (P : Program) (T : Ty) : Prop := compTy (compSorts (pCs P) (pSs P)) T = true

theorem sr_of_comp {T : Ty} (hT : CompP P T) {a b : Value} (h : TRq Ws P l T a b) : SR Ws P l T a b :=
  ⟨h, comp_no_closure hT (tr_valTy h)⟩

theorem rl_sr_comp {T : Ty} (hT : CompP P T) {xs ys : List Value} (h : RL (TRq Ws P l T) xs ys) :
    RL (SR Ws P l T) xs ys := rl_mono (fun _ _ => sr_of_comp hT) h
theorem rb_sr_comp {T : Ty} (hT : CompP P T) {xs ys : List BagEntry} (h : RB (TRq Ws P l T) xs ys) :
    RB (SR Ws P l T) xs ys := rb_mono (fun _ _ => sr_of_comp hT) h
theorem rm_sr_comp {K V : Ty} (hK : CompP P K) {xs ys : List MapEntry}
    (h : RM (TRq Ws P l K) (TRq Ws P l V) xs ys) : RM (SR Ws P l K) (TRq Ws P l V) xs ys :=
  rm_mono (fun _ _ => sr_of_comp hK) (fun _ _ h => h) h
theorem rl_tr {T : Ty} {xs ys : List Value} (h : RL (SR Ws P l T) xs ys) : RL (TRq Ws P l T) xs ys :=
  rl_mono (fun _ _ => And.left) h
theorem rb_tr {T : Ty} {xs ys : List BagEntry} (h : RB (SR Ws P l T) xs ys) : RB (TRq Ws P l T) xs ys :=
  rb_mono (fun _ _ => And.left) h
theorem rm_tr {K V : Ty} {xs ys : List MapEntry} (h : RM (SR Ws P l K) (TRq Ws P l V) xs ys) :
    RM (TRq Ws P l K) (TRq Ws P l V) xs ys := rm_mono (fun _ _ => And.left) (fun _ _ h => h) h

end

/-! ## Tuples and data values of the typed relation -/

section
variable {Ws : Oracle → Prop} {O : Oracle} {P : Program} {l : Leaf}

/-- Values of first-order types that are the same for the equality are related. -/
theorem trl_perm : ∀ {l : Leaf} {Ts : List Ty} {xs ys : List Value},
    foTys (pSs P) (foSorts (pCs P) (pSs P)) Ts = true → valTys (pCs P) (pSs P) Ts xs = true →
    valTys (pCs P) (pSs P) Ts ys = true → canonDs xs = canonDs ys → TRLq Ws P l Ts xs ys
  | _, [], [], [], _, _, _, _ => .nil
  | _, T :: Ts, x :: xs, y :: ys, hT, hx, hy, h => by
    simp only [foTys, valTys, canonDs, Bool.and_eq_true, List.cons.injEq] at hT hx hy h
    exact .cons (.perm hT.1 hx.1 hy.1 h.1) (trl_perm hT.2 hx.2 hy.2 h.2)
  | _, [], _ :: _, _, _, hx, _, _ | _, _ :: _, [], _, _, hx, _, _ => by simp [valTys] at hx
  | _, [], [], _ :: _, _, _, hy, _ | _, _ :: _, _ :: _, [], _, _, hy, _ => by simp [valTys] at hy

/-- Values related at a tuple type are tuples whose elements are related. -/
theorem tr_tuple_cases {Ts : List Ty} {a b : Value} (h : TRq Ws P l (.TupleType Ts) a b) :
    ∃ xs ys, a = .TupleV xs ∧ b = .TupleV ys ∧ TRLq Ws P l Ts xs ys := by
  cases h with
  | base h => simp [baseV] at h
  | tuple h => exact ⟨_, _, rfl, rfl, h⟩
  | perm hT ha hb hc =>
    cases a <;> simp only [valTy, baseV, Bool.false_eq_true] at ha
    cases b <;> simp only [valTy, baseV, Bool.false_eq_true] at hb
    simp only [canonD, Value.TupleV.injEq] at hc
    exact ⟨_, _, rfl, rfl, trl_perm (by simpa only [foTy] using hT) ha hb hc⟩

/-- Values related at a data type are data values of one constructor whose fields are related. -/
theorem tr_adt_cases {s : Id} {tps : List Ty} {a b : Value} (h : TRq Ws P l (.ADTType s tps) a b) :
    ∃ c t xs ys Fs, a = .ADTV c t xs ∧ b = .ADTV c t ys ∧
      ctorTys (pCs P) (pSs P) s tps c = some Fs ∧ TRLq Ws P l (erase_all Fs) xs ys ∧
      (sortEq (pSs P) s = true → ys = xs) := by
  cases h with
  | base h => simp [baseV] at h
  | adt hF h heq => exact ⟨_, _, _, _, _, rfl, rfl, hF, h, heq⟩
  | perm hT ha hb hc =>
    cases a <;> simp only [valTy, baseV, Bool.false_eq_true] at ha
    cases b <;> simp only [valTy, baseV, Bool.false_eq_true] at hb
    rename_i c t xs c' t' ys
    simp only [canonD, Value.ADTV.injEq, true_and] at hc
    obtain ⟨rfl, hc⟩ := hc
    simp only [Bool.and_eq_true, decide_eq_true_eq] at ha hb
    obtain ⟨rfl, ha⟩ := ha
    obtain ⟨rfl, hb⟩ := hb
    split at ha
    · rename_i Fs hF
      rw [hF] at hb
      refine ⟨_, _, _, _, _, rfl, rfl, hF, trl_perm (ctorTys_foTys hF hT) ha hb hc, fun hs => ?_⟩
      simp only [foTy, hs, Bool.not_true, Bool.false_and, Bool.false_eq_true] at hT
    · simp at ha

end

/-! ## Collections of the typed relation -/

section
variable {Ws : Oracle → Prop} {O : Oracle} {P : Program} {l : Leaf}

theorem tr_set_elems {T : Ty} {s s' : Value} (hn : ¬ CmpP P T)
    (h : TRq Ws P l (.SetType T) s s') : RL (TRq Ws P l T) (set_elems s) (set_elems s') := by
  cases h with
  | base h => simp [baseV] at h
  | perm hT => exact absurd (cmpTy_of_fo (by simpa only [foTy] using hT)) hn
  | setS hT => exact absurd hT hn
  | set h => exact tre_rl h

theorem tr_set_with {T : Ty} {s s' : Value} {xs ys : List Value} (hn : ¬ CmpP P T)
    (h : TRq Ws P l (.SetType T) s s') (hx : RL (TRq Ws P l T) xs ys) (hpx : prims_distinct xs = true)
    (hpy : prims_distinct ys = true) :
    TRq Ws P l (.SetType T) (set_with s xs) (set_with s' ys) := by
  cases h with
  | base h => simp [baseV] at h
  | perm hT => exact absurd (cmpTy_of_fo (by simpa only [foTy] using hT)) hn
  | setS hT => exact absurd hT hn
  | set _ hok => exact .set (rl_tre hx) ⟨storedOk_of hok.1 hpx, storedOk_of hok.2 hpy⟩

/-- Maps related at a map type are of stored types of the erasures of its types and of the distinct
keys of `storedOk`. -/
theorem tr_map_stored {K V k t k' t' : Ty} {xs ys : List MapEntry} {d d' : Value}
    (h : TRq Ws P l (.MapType K V) (.MapV k t xs d) (.MapV k' t' ys d')) :
    storedOk K k (map_keys xs) = true ∧ storedOk K k' (map_keys ys) = true ∧
      erase t = erase V ∧ erase t' = erase V := by
  have ha := tr_valTy h
  have hb := tr_valTy_r h
  simp only [valTy, Bool.and_eq_true, decide_eq_true_eq] at ha hb
  exact ⟨ha.1.2, hb.1.2, ha.2, hb.2⟩

/-- The keys of maps related at a map type are distinct. -/
theorem tr_map_pd {K V k t k' t' : Ty} {xs ys : List MapEntry} {d d' : Value}
    (h : TRq Ws P l (.MapType K V) (.MapV k t xs d) (.MapV k' t' ys d')) :
    prims_distinct (map_keys xs) = true ∧ prims_distinct (map_keys ys) = true :=
  ⟨(storedOk_iff.mp (tr_map_stored h).1).2, (storedOk_iff.mp (tr_map_stored h).2.1).2⟩

/-- Maps of the same stored types as related maps and of distinct keys satisfy `MapOk`. -/
theorem mapOk_of {K V k t k' t' : Ty} {xs ys xs' ys' : List MapEntry} {d d' : Value}
    (h : TRq Ws P l (.MapType K V) (.MapV k t xs d) (.MapV k' t' ys d'))
    (hx : prims_distinct (map_keys xs') = true) (hy : prims_distinct (map_keys ys') = true) :
    MapOk K V k t xs' ys' :=
  have hs := tr_map_stored h
  ⟨storedOk_of hs.1 hx, storedOk_of hs.1 hy, hs.2.2.1⟩

/-- Maps of the stored types of related maps and of distinct keys satisfy `MapsOk`. -/
theorem mapsOk_of {K V k t k' t' : Ty} {xs ys xs' ys' : List MapEntry} {d d' : Value}
    (h : TRq Ws P l (.MapType K V) (.MapV k t xs d) (.MapV k' t' ys d'))
    (hx : prims_distinct (map_keys xs') = true) (hy : prims_distinct (map_keys ys') = true) :
    MapsOk K V k t k' t' xs' ys' :=
  have hs := tr_map_stored h
  ⟨⟨storedOk_of hs.1 hx, storedOk_of hs.2.1 hy⟩, hs.2.2⟩

/-- A map with entries satisfying `valMap`, default satisfying `valTy`, and the stored types and
distinct keys of a related map satisfies `valTy`. -/
theorem valTy_map_of {K V k t k' t' : Ty} {xs ys zs : List MapEntry} {d d' δ : Value}
    (h : TRq Ws P l (.MapType K V) (.MapV k t xs d) (.MapV k' t' ys d'))
    (hz : valMap (pCs P) (pSs P) K V zs = true) (hδ : valTy (pCs P) (pSs P) V δ = true)
    (hp : prims_distinct (map_keys zs) = true) :
    valTy (pCs P) (pSs P) (.MapType K V) (.MapV k t zs δ) = true := by
  have hs := tr_map_stored h
  simp only [valTy, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨⟨⟨hz, hδ⟩, storedOk_of hs.1 hp⟩, hs.2.2.1⟩

theorem valTy_map_of_r {K V k t k' t' : Ty} {xs ys zs : List MapEntry} {d d' δ : Value}
    (h : TRq Ws P l (.MapType K V) (.MapV k t xs d) (.MapV k' t' ys d'))
    (hz : valMap (pCs P) (pSs P) K V zs = true) (hδ : valTy (pCs P) (pSs P) V δ = true)
    (hp : prims_distinct (map_keys zs) = true) :
    valTy (pCs P) (pSs P) (.MapType K V) (.MapV k' t' zs δ) = true := by
  have hs := tr_map_stored h
  simp only [valTy, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨⟨⟨hz, hδ⟩, storedOk_of hs.2.1 hp⟩, hs.2.2.2⟩

theorem tr_bag_entries {T : Ty} {s s' : Value} (h : TRq Ws P l (.BagType T) s s') :
    RB (TRq Ws P l T) (bag_entries s) (bag_entries s') := by
  cases h with
  | base h => simp [baseV] at h
  | bag h => exact trb_rb h
  | perm hT => simp [foTy] at hT

theorem tr_bag_with {T : Ty} {s s' : Value} {xs ys : List BagEntry} (h : TRq Ws P l (.BagType T) s s')
    (hx : RB (TRq Ws P l T) xs ys) : TRq Ws P l (.BagType T) (bag_with s xs) (bag_with s' ys) := by
  cases h with
  | base h => simp [baseV] at h
  | bag _ => exact .bag (rb_trb hx)
  | perm hT => simp [foTy] at hT

/-- Maps related at a map type have related entries and defaults. -/
theorem tr_map_inv {K V : Ty} {m m' : Value} (hn : ¬ foTy (pSs P) (foSorts (pCs P) (pSs P)) K = true)
    (h : TRq Ws P l (.MapType K V) m m') :
    ∃ k t xs ys d d', m = .MapV k t xs d ∧ m' = .MapV k t ys d' ∧
      RM (TRq Ws P l K) (TRq Ws P l V) xs ys ∧ TRq Ws P l V d d' := by
  cases h with
  | base h => simp [baseV] at h
  | map h hd _ => exact ⟨_, _, _, _, _, _, rfl, rfl, trm_rm h, hd⟩
  | perm hT => simp only [foTy, Bool.and_eq_true] at hT; exact absurd hT.1 hn
  | mapS hK => exact absurd hK hn

variable {n : Int} {e1 e2 : Env}

theorem er_tset {a : Expr} {T : Ty}
    (h : ER (TRq Ws P l (.SetType T)) (eval O P true n e1 a) (fun m => eval O P true m e2 a)) :
    ER (TRq Ws P l (.SetType T)) (eval_set O P true n e1 a) (fun m => eval_set O P true m e2 a) := by
  intro v hv
  rw [eval_set] at hv
  split at hv
  · rename_i w hw
    obtain ⟨N, w', hww, hN⟩ := h w hw
    split at hv
    · cases hv
      cases hww with
      | base h => simp [baseV] at h
      | set h' hok => exact ⟨N, _, .set h' hok, fun m hm => by dsimp only at hN ⊢; rw [eval_set, hN m hm]⟩
      | setS hT hx hy h' hm' hok =>
        exact ⟨N, _, .setS hT hx hy h' hm' hok, fun m hm => by
          dsimp only at hN ⊢; rw [eval_set, hN m hm]⟩
      | perm hT ha hb hc =>
        cases w'
        case SetV =>
          exact ⟨N, _, .perm hT ha hb hc, fun m hm => by
            dsimp only at hN ⊢; rw [eval_set, hN m hm]⟩
        all_goals simp [valTy, baseV] at hb
    · cases hv
  all_goals cases hv

theorem er_tbag {a : Expr} {T : Ty}
    (h : ER (TRq Ws P l (.BagType T)) (eval O P true n e1 a) (fun m => eval O P true m e2 a)) :
    ER (TRq Ws P l (.BagType T)) (eval_bag O P true n e1 a) (fun m => eval_bag O P true m e2 a) := by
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
variable {Ws : Oracle → Prop} {O : Oracle} {P : Program} {l : Leaf}

/-- Sets that are related once their elements are replaced. -/
def TSetRel (l : Leaf) (Ws : Oracle → Prop) (P : Program) (T : Ty) (u u' : Value) (zs zs' : List Value) : Prop :=
  TRq Ws P l (.SetType T) (set_with u zs) (set_with u' zs')

/-- Maps that are related once their entries are replaced. -/
def TMapRel (l : Leaf) (Ws : Oracle → Prop) (P : Program) (K V kt vt kt' vt' : Ty) (d d' : Value) (zs zs' : List MapEntry) : Prop :=
  TRq Ws P l (.MapType K V) (.MapV kt vt zs d) (.MapV kt' vt' zs' d')

theorem er_mono {α β : Type} {R R' : α → β → Prop} {r : Result α} {g : Int → Result β}
    (h : ER R r g) (hR : ∀ a b, R a b → R' a b) : ER R' r g := fun a ha => by
  obtain ⟨N, b, hab, hN⟩ := h a ha
  exact ⟨N, b, hR a b hab, hN⟩

/-- A relation together with properties of its two sides. -/
abbrev RBoth {α β : Type} (R : α → β → Prop) (A : α → Prop) (B : β → Prop) (a : α) (b : β) : Prop :=
  R a b ∧ A a ∧ B b

/-- Related results that also satisfy properties of their own sides. -/
theorem er_both {α β : Type} {R : α → β → Prop} {A : α → Prop} {B : β → Prop} {r : Result α}
    {g : Int → Result β} (h : ER R r g) (ha : ∀ a, r = .Ok a → A a) (hb : ∀ m b, g m = .Ok b → B b) :
    ER (RBoth R A B) r g := fun a hr => by
  obtain ⟨N, b, hab, hN⟩ := h a hr
  exact ⟨N, b, ⟨hab, ha a hr, hb N b (hN N (Int.le_refl N))⟩, hN⟩

/-- The elements of sets related at a set type are distinct. -/
theorem tr_set_pd {T : Ty} {u u' : Value} (h : TRq Ws P l (.SetType T) u u') :
    prims_distinct (set_elems u) = true ∧ prims_distinct (set_elems u') = true := by
  have ha := tr_valTy h
  have hb := tr_valTy_r h
  cases u <;> simp only [valTy, baseV, Bool.false_eq_true] at ha
  cases u' <;> simp only [valTy, baseV, Bool.false_eq_true] at hb
  simp only [Bool.and_eq_true] at ha hb
  exact ⟨(storedOk_iff.mp ha.2).2, (storedOk_iff.mp hb.2).2⟩

/-- Sets related at a first-order type have the same elements of each class. -/
theorem tr_set_fo {T : Ty} {u u' : Value} (hT : foI P (.SetType T)) (h : TRq Ws P l (.SetType T) u u') :
    ∃ t t' xs ys, u = .SetV t xs ∧ u' = .SetV t' ys ∧
      (∀ x ∈ xs, valTy (pCs P) (pSs P) T x = true) ∧
      (∀ y ∈ ys, valTy (pCs P) (pSs P) T y = true) ∧ ClassEq xs ys := by
  have ha := tr_valTy h
  have hb := tr_valTy_r h
  have hc := tr_fo h hT
  cases u <;> simp only [valTy, baseV, Bool.false_eq_true] at ha
  cases u' <;> simp only [valTy, baseV, Bool.false_eq_true] at hb
  simp only [Bool.and_eq_true] at ha hb
  exact ⟨_, _, _, _, rfl, rfl, valAll_iff.mp ha.1, valAll_iff.mp hb.1, canonD_set_iff.mp hc⟩

variable (hO : O.SoundRest) {n : Int}
include hO

omit hO in
/-- A bound on the sizes of the elements of a list. -/
theorem sizeOf_mem_lt {xs : List Value} (k : Nat) : ∀ x ∈ xs, sizeOf x < sizeOf xs + k := fun x hx => by
  have := List.sizeOf_lt_of_mem hx; omega

theorem er_set_contains (hM : CallMono O P) {T : Ty} (hc : CompP P T) {u u' w w' : Value} (huu : TRq Ws P l (.SetType T) u u')
    (hww : TRq Ws P l T w w') :
    ER Eq (O.set_contains P n (set_elems u) w) (fun m => O.set_contains P m (set_elems u') w') := by
  by_cases hT : CmpP P T
  · obtain ⟨t, t', xs, xs', rfl, rfl, hx, -⟩ := tr_setRel huu
    exact contains_setRel hO hT hx (erel_of_tr hww) (sr_of_comp hc hww).2
  · exact rr_set_contains' hO (sr_hv hO hM _) (rl_sr_comp hc (tr_set_elems hT huu)) (sr_of_comp hc hww)

theorem er_subset (hM : CallMono O P) {T : Ty} (hc : CompP P T) {u u' w w' : Value} (huu : TRq Ws P l (.SetType T) u u')
    (hww : TRq Ws P l (.SetType T) w w') :
    ER Eq (O.subset P n (set_elems u) (set_elems w)) (fun m => O.subset P m (set_elems u') (set_elems w')) := by
  by_cases hT : CmpP P T
  · obtain ⟨t, t', xs, xs', rfl, rfl, hx, -⟩ := tr_setRel huu
    obtain ⟨t2, t2', ys, ys', rfl, rfl, hy, -⟩ := tr_setRel hww
    exact subset_setRel hO hT hx hy fun x hxm => comp_no_closure hc ((setRel_typed hx).1 x hxm)
  · exact rr_subset' hO (sr_hv hO hM _) (rl_sr_comp hc (tr_set_elems hT huu))
      (rl_sr_comp hc (tr_set_elems hT hww))

theorem er_set_insert (hM : CallMono O P) {T : Ty} {u u' w w' : Value} (huu : TRq Ws P l (.SetType T) u u')
    (hww : TRq Ws P l T w w') :
    ER (TSetRel l Ws P T u u')
      (set_insert O P n (set_elems u) w) (fun m => set_insert O P m (set_elems u') w') := by
  by_cases hT : CmpP P T
  · obtain ⟨t, t', xs, xs', rfl, rfl, hx, hsx, hsy⟩ := tr_setRel huu
    obtain ⟨r1, h1, i1⟩ := set_insert_cmp hO hT (setRel_typed hx).1 (tr_valTy hww)
    obtain ⟨r2, h2, i2⟩ := set_insert_cmp hO hT (setRel_typed hx).2 (tr_valTy_r hww)
    intro r hr
    simp only [set_elems] at hr ⊢
    rw [h1] at hr; cases hr
    refine ⟨0, r2, ?_, fun m _ => h2 m⟩
    simp only [TSetRel, set_with]
    exact setRel_tr hT (insOf_setRel hT hx (tre_setRel (.cons hww .nil)) i1 i2)
      ⟨storedOk_of hsx (set_insert_pd hO (storedOk_iff.mp hsx).2 (h1 n)),
        storedOk_of hsy (set_insert_pd hO (storedOk_iff.mp hsy).2 (h2 n))⟩
  · obtain ⟨hpu, hpu'⟩ := tr_set_pd huu
    exact er_mono (er_both (rr_set_insert hO (sr_hv hO hM _) (tr_hc _) (tr_set_elems hT huu) hww)
      (fun _ h => set_insert_pd hO hpu h) (fun _ _ h => set_insert_pd hO hpu' h))
      fun _ _ h => tr_set_with hT huu h.1 h.2.1 h.2.2

theorem er_set_insert_all (hM : CallMono O P) {T : Ty} {u u' w w' : Value} (huu : TRq Ws P l (.SetType T) u u')
    (hww : TRq Ws P l (.SetType T) w w') :
    ER (TSetRel l Ws P T u u')
      (set_insert_all O P n (set_elems u) (set_elems w))
      (fun m => set_insert_all O P m (set_elems u') (set_elems w')) := by
  by_cases hT : CmpP P T
  · obtain ⟨t, t', xs, xs', rfl, rfl, hx, hsx, hsy⟩ := tr_setRel huu
    obtain ⟨t2, t2', ys, ys', rfl, rfl, hy, -⟩ := tr_setRel hww
    obtain ⟨r1, h1, i1⟩ := set_insert_all_cmp hO hT (setRel_typed hx).1 (setRel_typed hy).1
    obtain ⟨r2, h2, i2⟩ := set_insert_all_cmp hO hT (setRel_typed hx).2 (setRel_typed hy).2
    intro r hr
    simp only [set_elems] at hr ⊢
    rw [h1] at hr; cases hr
    refine ⟨0, r2, ?_, fun m _ => h2 m⟩
    simp only [TSetRel, set_with]
    exact setRel_tr hT (insOf_setRel hT hx hy i1 i2)
      ⟨storedOk_of hsx (set_insert_all_pd hO (storedOk_iff.mp hsx).2 (h1 n)),
        storedOk_of hsy (set_insert_all_pd hO (storedOk_iff.mp hsy).2 (h2 n))⟩
  · obtain ⟨hpu, hpu'⟩ := tr_set_pd huu
    exact er_mono (er_both (rr_set_insert_all hO (sr_hv hO hM _) (tr_hc _) (tr_set_elems hT huu)
      (tr_set_elems hT hww)) (fun _ h => set_insert_all_pd hO hpu h)
      (fun _ _ h => set_insert_all_pd hO hpu' h)) fun _ _ h => tr_set_with hT huu h.1 h.2.1 h.2.2

theorem er_set_filter (hM : CallMono O P) (keep : Bool) {T : Ty} (hc : CompP P T) {u u' w w' : Value} (huu : TRq Ws P l (.SetType T) u u')
    (hww : TRq Ws P l (.SetType T) w w') :
    ER (TSetRel l Ws P T u u')
      (set_filter O P n (set_elems u) (set_elems w) keep)
      (fun m => set_filter O P m (set_elems u') (set_elems w') keep) := by
  obtain ⟨hpu, hpu'⟩ := tr_set_pd huu
  by_cases hT : CmpP P T
  · obtain ⟨t, t', xs, xs', rfl, rfl, hx, hsx, hsy⟩ := tr_setRel huu
    obtain ⟨t2, t2', ys, ys', rfl, rfl, hy, -⟩ := tr_setRel hww
    exact er_mono (er_both (filter_setRel hO hT keep hx hy fun x hxm =>
        comp_no_closure hc ((setRel_typed hx).1 x hxm))
      (fun _ h => set_filter_pd hpu h) (fun _ _ h => set_filter_pd hpu' h))
      fun _ _ h => setRel_tr hT h.1 ⟨storedOk_of hsx h.2.1, storedOk_of hsy h.2.2⟩
  · exact er_mono (er_both (rr_set_filter hO (sr_hv hO hM _) keep (rl_sr_comp hc (tr_set_elems hT hww))
      (rl_sr_comp hc (tr_set_elems hT huu))) (fun _ h => set_filter_pd hpu h) (fun _ _ h => set_filter_pd hpu' h))
      fun _ _ h => tr_set_with hT huu (rl_tr h.1) h.2.1 h.2.2

end

section
variable {Ws : Oracle → Prop} {O : Oracle} {P : Program} {l : Leaf}

/-- Lookups in maps related at a first-order type find the same values. -/
theorem tr_map_fo {K V kt vt : Ty} {xs : List MapEntry} {d u' : Value} (hT : foI P (.MapType K V))
    (h : TRq Ws P l (.MapType K V) (.MapV kt vt xs d) u') :
    ∃ kt' vt' ys d', u' = .MapV kt' vt' ys d' ∧
      (∀ e ∈ xs, valTy (pCs P) (pSs P) K (entryKey e) = true ∧ valTy (pCs P) (pSs P) V (entryVal e) = true) ∧
      (∀ e ∈ ys, valTy (pCs P) (pSs P) K (entryKey e) = true ∧ valTy (pCs P) (pSs P) V (entryVal e) = true) ∧
      valTy (pCs P) (pSs P) V d = true ∧ valTy (pCs P) (pSs P) V d' = true ∧
      MapClassEq d d' xs ys ∧ canonD d = canonD d' := by
  have ha := tr_valTy h
  have hb := tr_valTy_r h
  have hc := tr_fo h hT
  cases u' <;> simp only [valTy, baseV, Bool.false_eq_true] at hb
  simp only [valTy, Bool.and_eq_true] at ha hb
  obtain ⟨hd, hce⟩ := canonD_map_iff.mp hc
  exact ⟨_, _, _, _, rfl, valMap_iff.mp ha.1.1.1, valMap_iff.mp hb.1.1.1, ha.1.1.2, hb.1.1.2, hce, hd⟩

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

theorem trc_tail {K V : Ty} {d d' : Value} {xs ys : List MapEntry} (h : TRCq Ws P l K V d d' xs ys) :
    TRMq Ws P l K V xs.tail ys.tail := by
  cases h with
  | same h =>
    cases h with
    | nil => exact .nil
    | cons _ _ t => exact t
  | left | right => exact .nil

theorem map_keys_valTy {K V kt vt : Ty} {xs : List MapEntry} {d u' : Value}
    (h : TRq Ws P l (.MapType K V) (.MapV kt vt xs d) u') :
    (∀ e ∈ xs, valTy (pCs P) (pSs P) K (entryKey e) = true) ∧
      ∀ ys d' kt' vt', u' = .MapV kt' vt' ys d' → ∀ e ∈ ys, valTy (pCs P) (pSs P) K (entryKey e) = true := by
  have ha := tr_valTy h
  have hb := tr_valTy_r h
  simp only [valTy, Bool.and_eq_true] at ha
  refine ⟨fun e he => (valMap_iff.mp ha.1.1.1 e he).1, fun ys d' kt' vt' hu e he => ?_⟩
  subst hu
  simp only [valTy, Bool.and_eq_true] at hb
  exact (valMap_iff.mp hb.1.1.1 e he).1

variable (hO : O.SoundRest) {n : Int}
include hO

theorem er_map_get (hM : CallMono O P) {K V kt vt : Ty} (hc : CompP P K) {xs : List MapEntry} {d u' k k' : Value}
    (huu : TRq Ws P l (.MapType K V) (.MapV kt vt xs d) u') (hkk : TRq Ws P l K k k') :
    ∃ kt' vt' ys d', u' = .MapV kt' vt' ys d' ∧
      ER (TRq Ws P l V) (O.map_get P n xs k d) (fun m => O.map_get P m ys k' d') := by
  by_cases hfo : foI P (.MapType K V)
  · obtain ⟨_, _, ys, d', rfl, hx, hy, hd, hd', hc, hdd⟩ := tr_map_fo hfo huu
    obtain ⟨hK, hV⟩ := foI_map hfo
    refine ⟨_, _, ys, d', rfl, fun r hr => ?_⟩
    rw [map_get_fo hO hK (tr_valTy hkk) fun e he => (hx e he).1] at hr; cases hr
    refine ⟨0, _, ?_, fun m _ => by dsimp only; rw [map_get_fo hO hK (tr_valTy_r hkk) fun e he => (hy e he).1]⟩
    rw [← eqKey_eq_iff.mpr (tr_fo hkk hK)]
    exact .perm hV (valTy_lookup _ (fun e he => (hx e he).2) hd) (valTy_lookup _ (fun e he => (hy e he).2) hd')
      (hc _)
  by_cases hK : foTy (pSs P) (foSorts (pCs P) (pSs P)) K = true
  · obtain ⟨_, _, ys, d', rfl, hX, hd⟩ := tr_map_cls hK hfo huu
    have hvx := (map_keys_valTy huu).1
    have hvy := (map_keys_valTy huu).2 _ _ _ _ rfl
    refine ⟨_, _, ys, d', rfl, fun r hr => ?_⟩
    rw [map_get_fo hO hK (tr_valTy hkk) hvx] at hr; cases hr
    refine ⟨0, _, ?_, fun m _ => by dsimp only; rw [map_get_fo hO hK (tr_valTy_r hkk) hvy]⟩
    rw [← eqKey_eq_iff.mpr (tr_fo hkk hK)]
    exact lookupK_rel (hX _) hd
  · obtain ⟨_, _, _, ys, _, d', h0, rfl, hys, hd⟩ := tr_map_inv hK huu
    cases h0
    exact ⟨_, _, ys, d', rfl, rr_map_get' hO (sr_hv hO hM _) (rm_sr_comp hc hys) (sr_of_comp hc hkk) hd⟩

theorem er_map_put (hM : CallMono O P) {K V kt vt : Ty} (hc : CompP P K) {xs : List MapEntry} {d u' k k' w w' : Value}
    (huu : TRq Ws P l (.MapType K V) (.MapV kt vt xs d) u') (hkk : TRq Ws P l K k k') (hww : TRq Ws P l V w w') :
    ∃ kt' vt' ys d', u' = .MapV kt' vt' ys d' ∧
      ER (TMapRel l Ws P K V kt vt kt' vt' d d')
        (map_put O P n xs k w) (fun m => map_put O P m ys k' w') := by
  by_cases hfo : foI P (.MapType K V)
  · obtain ⟨_, _, ys, d', rfl, hx, hy, hd, hd', hc, hdd⟩ := tr_map_fo hfo huu
    obtain ⟨hK, hV⟩ := foI_map hfo
    have hk := tr_valTy hkk
    have hk' := tr_valTy_r hkk
    obtain ⟨r, hr, hrs, hrc⟩ := map_remove_fo hO hK (n := n) hk fun e he => (hx e he).1
    obtain ⟨r', hr', hrs', hrc'⟩ := map_remove_fo hO hK (n := n) hk' fun e he => (hy e he).1
    have hp := map_put_pd hO (tr_map_pd huu).1 (k := k) (v := w) (by rw [map_put, hr])
    have hp' := map_put_pd hO (tr_map_pd huu).2 (k := k') (v := w') (by rw [map_put, hr'])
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
    refine .perm hfo ?_ ?_ (canonD_map_iff.mpr ⟨hdd,
      mapClassEq_put hc (tr_fo hkk hK) (tr_fo hww hV) hrc hrc'⟩)
    · exact valTy_map_of huu (hval hrs hx hk (tr_valTy hww)) hd hp
    · exact valTy_map_of_r huu (hval hrs' hy hk' (tr_valTy_r hww)) hd' hp'
  by_cases hK : foTy (pSs P) (foSorts (pCs P) (pSs P)) K = true
  · obtain ⟨_, _, ys, d', rfl, hX, hd⟩ := tr_map_cls hK hfo huu
    have hvx := (map_keys_valTy huu).1
    have hvy := (map_keys_valTy huu).2 _ _ _ _ rfl
    have hk := tr_valTy hkk
    have hk' := tr_valTy_r hkk
    have hke := eqKey_eq_iff.mpr (tr_fo hkk hK)
    obtain ⟨r, hr, -, hrc⟩ := map_remove_fo hO hK (n := n) hk hvx
    obtain ⟨r', hr', -, hrc'⟩ := map_remove_fo hO hK (n := n) hk' hvy
    have hp := map_put_pd hO (tr_map_pd huu).1 (k := k) (v := w) (by rw [map_put, hr])
    have hp' := map_put_pd hO (tr_map_pd huu).2 (k := k') (v := w') (by rw [map_put, hr'])
    refine ⟨_, _, ys, d', rfl, fun z hz => ?_⟩
    rw [map_put, hr] at hz; cases hz
    refine ⟨0, _, ?_, fun m _ => by
      dsimp only; rw [map_put, map_remove_fuel hO hK (n := n) hk' hvy, hr']⟩
    unfold TMapRel
    refine .mapS hK (fun κ => ?_) hd (mapsOk_of huu hp hp')
    by_cases hκ : eqKey k = κ
    · subst hκ
      have e1 : clsE (eqKey k) (.MapEntry k w :: r) = .MapEntry k w :: clsE (eqKey k) r := by
        simp [clsE, entryKey]
      have e2 : clsE (eqKey k) (.MapEntry k' w' :: r') = .MapEntry k' w' :: clsE (eqKey k) r' := by
        simp [clsE, entryKey, hke]
      rw [e1, e2, hrc, hrc', ite_eq_left rfl, ite_eq_left hke]
      exact .same (.cons hkk hww (trc_tail (hX _)))
    · have e1 : clsE κ (.MapEntry k w :: r) = clsE κ r := by
        simp [clsE, entryKey, hκ]
      have e2 : clsE κ (.MapEntry k' w' :: r') = clsE κ r' := by
        simp [clsE, entryKey, ← hke, hκ]
      rw [e1, e2, hrc, hrc', ite_eq_right (Ne.symm hκ), ite_eq_right (by rw [← hke]; exact Ne.symm hκ)]
      exact hX κ
  · obtain ⟨_, _, _, ys, _, d', h0, rfl, hys, hd⟩ := tr_map_inv hK huu
    cases h0
    have hpd := tr_map_pd huu
    exact ⟨_, _, ys, d', rfl, er_mono (er_both (rr_map_put (sr_hv hO hM _) (rm_sr_comp hc hys) (sr_of_comp hc hkk) hww)
      (fun _ h => map_put_pd hO hpd.1 h) (fun _ _ h => map_put_pd hO hpd.2 h))
      fun _ _ h => .map (rm_trm (rm_tr h.1)) hd (mapOk_of huu h.2.1 h.2.2)⟩

end

section
variable {Ws : Oracle → Prop} {O : Oracle} {P : Program} {l : Leaf} (hO : O.SoundRest) {n : Int}
include hO

/-- Merges of maps of first-order types, under related masks, give related maps. -/
theorem merge_fo {K V kt1 vt1 kt2 vt2 : Ty} (hfm : foI P (.MapType K V)) {u u' d1 d2 m1' m2' : Value}
    {xs ys : List MapEntry} (huu : TRq Ws P l (.SetType K) u u')
    (h1 : TRq Ws P l (.MapType K V) (.MapV kt1 vt1 xs d1) m1')
    (h2 : TRq Ws P l (.MapType K V) (.MapV kt2 vt2 ys d2) m2') :
    ∃ kt1' vt1' kt2' vt2' xs' d1' ys' d2' R R' zs zs', m1' = .MapV kt1' vt1' xs' d1' ∧
      m2' = .MapV kt2' vt2' ys' d2' ∧
      map_without O P n ys (set_elems u) = .Ok R ∧ map_take O P n R (set_elems u) xs d1 = .Ok zs ∧
      (∀ m, map_without O P m ys' (set_elems u') = .Ok R') ∧
      (∀ m, map_take O P m R' (set_elems u') xs' d1' = .Ok zs') ∧
      TRq Ws P l (.MapType K V) (.MapV kt2 vt2 zs d2) (.MapV kt2' vt2' zs' d2') := by
  obtain ⟨hK, hV⟩ := foI_map hfm
  have hfs : foI P (.SetType K) := by simpa only [foI, foTy] using hK
  obtain ⟨t, t', ks, ks', rfl, rfl, hks, hks', hck⟩ := tr_set_fo hfs huu
  obtain ⟨_, _, xs', d1', rfl, hx, hx', hd1, hd1', hc1, -⟩ := tr_map_fo hfm h1
  obtain ⟨_, _, ys', d2', rfl, hy, hy', hd2, hd2', hc2, hdd2⟩ := tr_map_fo hfm h2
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
      valMap (pCs P) (pSs P) K V r = true := by
    intro l ks xs r d δ hl hks hxs hd _ hm
    refine valMap_iff.mpr fun e he => ?_
    rcases hm e he with he | ⟨k, hk, rfl⟩
    · exact hw hl e he
    · exact ⟨hks k hk, valTy_lookup _ (fun e he => (hxs e he).2) hd⟩
  refine ⟨_, _, _, _, xs', d1', ys', d2', _, _, r, r', rfl, rfl, map_without_fo hO hK hks (fun e he => (hy e he).1), hr,
    fun m => map_without_fo hO hK hks' (fun e he => (hy' e he).1),
    fun m => by rw [map_take_fuel hO hK (n := n) (fun e he => (hx' e he).1) hks'
      (fun e he => (hw hy' e he).1), hr'], ?_⟩
  have hpw := map_without_pd (tr_map_pd h2).1 (map_without_fo hO hK (n := n) hks (fun e he => (hy e he).1))
  have hpw' := map_without_pd (tr_map_pd h2).2
    (map_without_fo hO hK (n := n) hks' (fun e he => (hy' e he).1))
  exact .perm hfm (valTy_map_of h2 (hval hy hks hx hd1 hd2 hrm) hd2 (map_take_pd hO hpw hr))
    (valTy_map_of_r h2 (hval hy' hks' hx' hd1' hd2' hrm') hd2' (map_take_pd hO hpw' hr'))
    (canonD_map_iff.mpr ⟨hdd2, mapClassEq_take hc1 hc2 hck hrc hrc'⟩)

end

section
variable {Ws : Oracle → Prop} {O : Oracle} {P : Program} {l : Leaf}

variable (hO : O.SoundRest) {n : Int}
include hO

/-- Merges of maps of first-order keys and other values, under related masks, give maps related
class by class. -/
theorem merge_cls {K V kt1 vt1 kt2 vt2 : Ty} (hK : foTy (pSs P) (foSorts (pCs P) (pSs P)) K = true)
    (hfm : ¬ foI P (.MapType K V)) {u u' d1 d2 m1' m2' : Value}
    {xs ys : List MapEntry} (huu : TRq Ws P l (.SetType K) u u')
    (h1 : TRq Ws P l (.MapType K V) (.MapV kt1 vt1 xs d1) m1')
    (h2 : TRq Ws P l (.MapType K V) (.MapV kt2 vt2 ys d2) m2') :
    ∃ kt1' vt1' kt2' vt2' xs' d1' ys' d2' R R' zs zs', m1' = .MapV kt1' vt1' xs' d1' ∧
      m2' = .MapV kt2' vt2' ys' d2' ∧
      map_without O P n ys (set_elems u) = .Ok R ∧ map_take O P n R (set_elems u) xs d1 = .Ok zs ∧
      (∀ m, map_without O P m ys' (set_elems u') = .Ok R') ∧
      (∀ m, map_take O P m R' (set_elems u') xs' d1' = .Ok zs') ∧
      TRq Ws P l (.MapType K V) (.MapV kt2 vt2 zs d2) (.MapV kt2' vt2' zs' d2') := by
  have hfs : foI P (.SetType K) := by simpa only [foI, foTy] using hK
  obtain ⟨t, t', ks, ks', rfl, rfl, hks, hks', hck⟩ := tr_set_fo hfs huu
  obtain ⟨_, _, xs', d1', rfl, hX, hd1⟩ := tr_map_cls hK hfm h1
  obtain ⟨_, _, ys', d2', rfl, hY, hd2⟩ := tr_map_cls hK hfm h2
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
  have hpw := map_without_pd (tr_map_pd h2).1 (map_without_fo hO hK (n := n) hks hvy)
  have hpw' := map_without_pd (tr_map_pd h2).2 (map_without_fo hO hK (n := n) hks' hvy')
  refine .mapS hK (fun κ => ?_) hd2 (mapsOk_of h2 (map_take_pd hO hpw hr) (map_take_pd hO hpw' hr'))
  rw [hrc κ, hrc' κ]
  rw [clsE_without, clsE_without]
  by_cases hc : cls κ ks = []
  · have hc' := (hck κ).mp hc
    rw [ite_eq_left hc, ite_eq_left hc', hc, hc']; exact hY κ
  · have hc' : cls κ ks' ≠ [] := fun h' => hc ((hck κ).mpr h')
    rw [ite_eq_right hc, ite_eq_right hc', takeK_nil _ _ _ _ hc, takeK_nil _ _ _ _ hc']
    have hm := mem_cls.mp (List.getLast_mem hc)
    have hm' := mem_cls.mp (List.getLast_mem hc')
    exact .same (.cons (.perm hK (hks _ hm.1) (hks' _ hm'.1) (eqKey_eq_iff.mp (hm.2.trans hm'.2.symm)))
      (lookupK_rel (hX κ) hd1) .nil)

end

end Inox.Joined
