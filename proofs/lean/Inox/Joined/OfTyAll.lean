/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.ValueRange
public import Inox.Joined.Stored
public import Inox.Joined.FoEq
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
# Values of the shape of their types are values of their types

`valTy` checks that a value has the shape of a type: scalars within the ranges of their types,
data values of the arity and type arguments of their sorts, sets and maps of their stored types
and of distinct elements and keys, and the parts of values of the shapes of their types. The typed
relation relates values of `valTy` (`tr_valTy`, `tr_valTy_r`).

This file shows that a value of the shape of the erasure of a type is a value of that type, as
`OfTy` states it, at every type (`ofTy_of_valTy_erase`). So values that the typed relation relates,
such as the results of evaluation of type-checked expressions, are values of their types
(`ofTy_of_tr_erase`, `ofTy_of_tr_erase_r`).

The data types of `OfTy` substitute the type arguments of their sorts in the types of their
fields (`substTy`), where `valTy` erases the types of the fields and then substitutes the erased
type arguments (`esubst`). Both give the same erased types (`erase_tsubst_substTy`).
-/

namespace Inox.Joined

open Inox.Semantics
open Inox.Simplified (OfTy OfTys substTy substTys substPs substParams)

/-! ## Erased substitutions -/

/-- The substitution with its types erased. -/
def eraseSub (σ : List (Id × Ty)) : List (Id × Ty) := σ.map fun p => (p.1, erase p.2)

theorem lookup_eraseSub (a : Id) : ∀ σ : List (Id × Ty), (eraseSub σ).lookup a = (σ.lookup a).map erase
  | [] => rfl
  | (b, T) :: σ => by
    simp only [eraseSub, List.map_cons, List.lookup_cons]
    split
    · rfl
    · exact lookup_eraseSub a σ

theorem zip_erase_all : ∀ (tps : List Id) (Ts : List Ty), tps.zip (erase_all Ts) = eraseSub (tps.zip Ts)
  | [], _ => rfl
  | _ :: _, [] => rfl
  | a :: tps, T :: Ts => by
    simp only [erase_all_cons, List.zip_cons_cons, eraseSub, List.map_cons]
    rw [zip_erase_all tps Ts]
    rfl

theorem erase_all_append_types : ∀ (a b : List Ty),
    erase_all (append_types a b) = append_types (erase_all a) (erase_all b)
  | [], _ => by simp [append_types]
  | T :: a, b => by simp only [append_types, erase_all_cons, erase_all_append_types a b]

theorem tsubsts_append_types (f : Id → Option Ty) : ∀ (a b : List Ty),
    Inox.Local.tsubsts f (append_types a b) =
      append_types (Inox.Local.tsubsts f a) (Inox.Local.tsubsts f b)
  | [], _ => by simp [append_types, Inox.Local.tsubsts]
  | T :: a, b => by simp only [append_types, Inox.Local.tsubsts, tsubsts_append_types f a b]

mutual
/-- Erasing, substituting the erased type arguments and erasing gives the erasure of `substTy`. -/
theorem erase_tsubst_substTy (σ : List (Id × Ty)) : ∀ T : Ty,
    erase (Inox.Local.tsubst (fun x => (eraseSub σ).lookup x) (erase T)) = erase (substTy σ T)
  | .TypeParameter a => by
    simp only [erase, Inox.Local.tsubst, substTy, lookup_eraseSub]
    cases σ.lookup a with
    | none => rfl
    | some U => simp [erase_erase]
  | .TupleType Ts => by
    simp only [erase, Inox.Local.tsubst, substTy, erase_tsubsts_substTys σ Ts]
  | .SetType T => by
    simp only [erase, Inox.Local.tsubst, substTy, erase_tsubst_substTy σ T]
  | .BagType T => by
    simp only [erase, Inox.Local.tsubst, substTy, erase_tsubst_substTy σ T]
  | .MapType K V => by
    simp only [erase, Inox.Local.tsubst, substTy, erase_tsubst_substTy σ K, erase_tsubst_substTy σ V]
  | .FunctionType Ts U => by
    simp only [erase, Inox.Local.tsubst, substTy, erase_tsubsts_substTys σ Ts, erase_tsubst_substTy σ U]
  | .ADTType s Ts => by
    simp only [erase, Inox.Local.tsubst, substTy, erase_tsubsts_substTys σ Ts]
  | .RefinementType _ T _ => by
    simp only [erase, substTy]
    exact erase_tsubst_substTy σ T
  | .PiType ps U => by
    simp only [erase, Inox.Local.tsubst, substTy, erase_tsubsts_substPs σ ps, erase_tsubst_substTy σ U]
  | .SigmaType ps U => by
    simp only [erase, Inox.Local.tsubst, substTy, tsubsts_append_types, erase_all_append_types,
      erase_tsubsts_substPs σ ps]
    simp only [Inox.Local.tsubsts, erase_all_cons, erase_tsubst_substTy σ U]
    rfl
  | .IntegerType | .BooleanType | .UnitType | .CharType | .RealType | .StringType
  | .BVType _ _ | .FPType _ _ | .RoundingModeType | .PropType => rfl
theorem erase_tsubsts_substTys (σ : List (Id × Ty)) : ∀ Ts : List Ty,
    erase_all (Inox.Local.tsubsts (fun x => (eraseSub σ).lookup x) (erase_all Ts)) =
      erase_all (substTys σ Ts)
  | [] => rfl
  | T :: Ts => by
    simp only [erase_all_cons, Inox.Local.tsubsts, substTys, erase_tsubst_substTy σ T,
      erase_tsubsts_substTys σ Ts]
theorem erase_tsubsts_substPs (σ : List (Id × Ty)) : ∀ ps : List Param,
    erase_all (Inox.Local.tsubsts (fun x => (eraseSub σ).lookup x) (erase_params ps)) =
      erase_params (substPs σ ps)
  | [] => rfl
  | .Param _ T :: ps => by
    simp only [erase_params, Inox.Local.tsubsts, substPs, erase_all_cons,
      erase_tsubst_substTy σ T, erase_tsubsts_substPs σ ps]
end

theorem erase_all_params : ∀ Ts : List Ty, erase_all Ts = erase_params (Ts.map (Param.Param ""))
  | [] => rfl
  | T :: Ts => by simp only [erase_all_cons, List.map_cons, erase_params, erase_all_params Ts]

theorem append_erase_params (U : Ty) : ∀ ps : List Param,
    append_types (erase_params ps) [erase U] = erase_params (ps ++ [.Param "" U])
  | [] => by simp [append_types, erase_params]
  | .Param _ T :: ps => by
    simp only [erase_params, append_types, List.cons_append, append_erase_params U ps]

/-! ## Scalars -/

/-- A real whose denominator is positive and coprime with its numerator is a rational. -/
theorem rat_of_canon {n d : Int} (h0 : 0 < d) (hg : Inox.Semantics.gcd (Inox.Semantics.abs n) d = 1) :
    ∃ q : ℚ, n = q.num ∧ d = q.den := by
  have ha : Inox.Semantics.abs n = (n.natAbs : Int) := by
    unfold Inox.Semantics.abs; split <;> omega
  have hd : d = (d.toNat : Int) := by omega
  rw [ha, hd, Inox.Bridge.gcd_nat] at hg
  have hc : n.natAbs.Coprime d.toNat := by exact_mod_cast hg
  exact ⟨⟨n, d.toNat, by omega, hc⟩, rfl, hd⟩

theorem bound_of_valid_chars : ∀ {xs : List Int}, valid_chars xs = true →
    ∀ c ∈ xs, 0 ≤ c ∧ c < 196608
  | [], _, _, h => by cases h
  | c :: xs, h, d, hd => by
    simp only [valid_chars, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases List.mem_cons.mp hd with rfl | hd
    · omega
    · exact bound_of_valid_chars h.2 d hd

/-! ## Values of the shapes of types -/

theorem lookup_sort_name : ∀ {ss : List ADTSort} {s t : Id} {tps : List Id} {inv eq : Option Id},
    lookup_sort ss s = .Ok (.Sort t tps inv eq) → t = s
  | [], _, _, _, _, _, h => by simp [lookup_sort] at h
  | .Sort u a b c :: ss, s, t, tps, inv, eq, h => by
    rw [lookup_sort] at h
    split at h
    · next hs => cases h; exact hs.symm
    · exact lookup_sort_name h

section
variable {cs : List Constructor} {ss : List ADTSort}

/-- Erasing parameters keeps their number. -/
theorem erase_params_length : ∀ ps : List Param, (erase_params ps).length = ps.length
  | [] => rfl
  | .Param _ _ :: ps => by simp [erase_params, erase_params_length ps]

mutual
/-- A value of the shape of the erasure of a type is a value of the type. -/
theorem ofTy_of_valTy_erase : ∀ (T : Ty) (v : Value), valTy cs ss (erase T) v = true →
    OfTy cs ss T v
  | .IntegerType, v, h => by
    cases v <;> simp [erase, valTy, baseV] at h; exact .int _
  | .BooleanType, v, h => by
    cases v <;> simp [erase, valTy, baseV] at h; exact .bool _
  | .UnitType, v, h => by
    cases v <;> simp [erase, valTy, baseV] at h; exact .unit
  | .RoundingModeType, v, h => by
    cases v <;> simp [erase, valTy, baseV] at h; exact .rm _
  | .TypeParameter a, v, h => by
    cases v <;> simp [erase, valTy, baseV] at h; exact h ▸ .tparam _ _
  | .CharType, v, h => by
    cases v <;> simp [erase, valTy, baseV, value_in_range] at h; exact .char h
  | .RealType, v, h => by
    cases v <;> simp [erase, valTy, baseV, value_in_range] at h
    exact .real (rat_of_canon h.1 h.2)
  | .StringType, v, h => by
    cases v <;> simp [erase, valTy, baseV, value_in_range] at h
    exact .str (bound_of_valid_chars h)
  | .BVType s w, v, h => by
    cases v <;> simp [erase, valTy, baseV, value_in_range] at h
    obtain ⟨⟨rfl, rfl⟩, hw, hx, hx'⟩ := h
    exact .bv ⟨hw, hx, by rw [← pow2_eq' (by omega)]; exact hx'⟩
  | .FPType e m, v, h => by
    cases v <;> simp [erase, valTy, baseV, value_in_range, fp_bits_ok, fp_format] at h
    obtain ⟨⟨rfl, rfl⟩, ⟨⟨he, hm⟩, hx, hx'⟩, hc⟩ := h
    exact .fp ⟨hx, by rw [← pow2_eq' (by omega)]; exact hx'⟩ hc ⟨he, hm⟩
  | .PropType, v, h => by
    cases v <;> simp [erase, valTy, baseV] at h; exact .prop
  | .FunctionType _ _, v, h => by
    cases v <;> simp [erase, valTy, baseV] at h; exact .fn
  | .PiType _ _, v, h => by
    cases v <;> simp [erase, valTy, baseV] at h; exact .pi
  | .RefinementType _ T _, v, h => by
    simp only [erase] at h
    exact .refine (ofTy_of_valTy_erase T v h)
  | .TupleType Ts, .TupleV xs, h => by
    simp only [erase, valTy] at h
    rw [erase_all_params] at h
    exact .tuple (ofTys_of_valTys_erase _ xs h)
  | .SigmaType ps U, .TupleV xs, h => by
    simp only [erase, valTy] at h
    rw [append_erase_params] at h
    exact .sigma (ofTys_of_valTys_erase _ xs h)
  | .SetType A, .SetV t xs, h => by
    simp only [erase, valTy, Bool.and_eq_true] at h
    obtain ⟨hx, hs⟩ := h
    obtain ⟨he, hp⟩ := storedOk_iff.mp hs
    exact .set (ofTy_all A xs hx) (by rw [he, erase_erase]) (nodup_of_prims_distinct hp)
  | .BagType A, .BagV _ xs, h => by
    simp only [erase, valTy] at h
    exact .bag (ofTy_bag A xs h)
  | .MapType K V, .MapV k t es d, h => by
    simp only [erase, valTy, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨hm, hd⟩, hs⟩, ht⟩ := h
    obtain ⟨hek, hp⟩ := storedOk_iff.mp hs
    obtain ⟨hk, hw⟩ := ofTy_map K V es hm
    exact .map hk hw (ofTy_of_valTy_erase V d hd) (by rw [hek, erase_erase])
      (by rw [ht, erase_erase]) (nodup_of_prims_distinct hp)
  | .ADTType s tps, .ADTV c t xs, h => by
    simp only [erase, valTy, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨rfl, h⟩ := h
    split at h
    · rename_i Fs heq
      unfold ctorTys at heq
      split at heq
      · rename_i c' s' fs nm tparams inv eq hc hs
        split at heq
        · rename_i hss
          simp only [Option.some.injEq] at heq
          subst heq
          simp only [Bool.and_eq_true, beq_iff_eq] at hss
          obtain ⟨rfl, hl⟩ := hss
          obtain ⟨-, k0, fs0, hk⟩ := Inox.Simplified.lookup_ctor_mem hc
          cases hk
          have hnm := lookup_sort_name hs
          subst hnm
          rw [erase_all_len] at hl
          refine .adt hc hs hl ?_ rfl
          rw [zip_erase_all] at h
          exact ofTys_fields (tparams.zip tps) fs xs h
        · cases heq
      · cases heq
    · cases h
  | .TupleType _, .IntV _, h | .TupleType _, .BoolV _, h | .TupleType _, .UnitV, h
  | .TupleType _, .CharV _, h | .TupleType _, .RealV _ _, h | .TupleType _, .StringV _, h
  | .TupleType _, .BVV _ _ _, h | .TupleType _, .FPV _ _ _, h | .TupleType _, .RoundingModeV _, h
  | .TupleType _, .GenericV _ _, h
  | .TupleType _, .ClosureV _ _ _, h | .TupleType _, .SetV _ _, h | .TupleType _, .BagV _ _, h
  | .TupleType _, .MapV _ _ _ _, h | .TupleType _, .ADTV _ _ _, h | .TupleType _, .PropV _ _, h
  | .SigmaType _ _, .IntV _, h | .SigmaType _ _, .BoolV _, h | .SigmaType _ _, .UnitV, h
  | .SigmaType _ _, .CharV _, h | .SigmaType _ _, .RealV _ _, h | .SigmaType _ _, .StringV _, h
  | .SigmaType _ _, .BVV _ _ _, h | .SigmaType _ _, .FPV _ _ _, h
  | .SigmaType _ _, .RoundingModeV _, h | .SigmaType _ _, .GenericV _ _, h
  | .SigmaType _ _, .ClosureV _ _ _, h
  | .SigmaType _ _, .SetV _ _, h | .SigmaType _ _, .BagV _ _, h
  | .SigmaType _ _, .MapV _ _ _ _, h | .SigmaType _ _, .ADTV _ _ _, h
  | .SigmaType _ _, .PropV _ _, h
  | .SetType _, .IntV _, h | .SetType _, .BoolV _, h | .SetType _, .UnitV, h
  | .SetType _, .CharV _, h | .SetType _, .RealV _ _, h | .SetType _, .StringV _, h
  | .SetType _, .BVV _ _ _, h | .SetType _, .FPV _ _ _, h | .SetType _, .RoundingModeV _, h
  | .SetType _, .GenericV _ _, h
  | .SetType _, .ClosureV _ _ _, h | .SetType _, .TupleV _, h | .SetType _, .BagV _ _, h
  | .SetType _, .MapV _ _ _ _, h | .SetType _, .ADTV _ _ _, h | .SetType _, .PropV _ _, h
  | .BagType _, .IntV _, h | .BagType _, .BoolV _, h | .BagType _, .UnitV, h
  | .BagType _, .CharV _, h | .BagType _, .RealV _ _, h | .BagType _, .StringV _, h
  | .BagType _, .BVV _ _ _, h | .BagType _, .FPV _ _ _, h | .BagType _, .RoundingModeV _, h
  | .BagType _, .GenericV _ _, h
  | .BagType _, .ClosureV _ _ _, h | .BagType _, .TupleV _, h | .BagType _, .SetV _ _, h
  | .BagType _, .MapV _ _ _ _, h | .BagType _, .ADTV _ _ _, h | .BagType _, .PropV _ _, h
  | .MapType _ _, .IntV _, h | .MapType _ _, .BoolV _, h | .MapType _ _, .UnitV, h
  | .MapType _ _, .CharV _, h | .MapType _ _, .RealV _ _, h | .MapType _ _, .StringV _, h
  | .MapType _ _, .BVV _ _ _, h | .MapType _ _, .FPV _ _ _, h
  | .MapType _ _, .RoundingModeV _, h | .MapType _ _, .GenericV _ _, h
  | .MapType _ _, .ClosureV _ _ _, h
  | .MapType _ _, .TupleV _, h | .MapType _ _, .SetV _ _, h | .MapType _ _, .BagV _ _, h
  | .MapType _ _, .ADTV _ _ _, h | .MapType _ _, .PropV _ _, h
  | .ADTType _ _, .IntV _, h | .ADTType _ _, .BoolV _, h | .ADTType _ _, .UnitV, h
  | .ADTType _ _, .CharV _, h | .ADTType _ _, .RealV _ _, h | .ADTType _ _, .StringV _, h
  | .ADTType _ _, .BVV _ _ _, h | .ADTType _ _, .FPV _ _ _, h
  | .ADTType _ _, .RoundingModeV _, h | .ADTType _ _, .GenericV _ _, h
  | .ADTType _ _, .ClosureV _ _ _, h
  | .ADTType _ _, .TupleV _, h | .ADTType _ _, .SetV _ _, h | .ADTType _ _, .BagV _ _, h
  | .ADTType _ _, .MapV _ _ _ _, h | .ADTType _ _, .PropV _ _, h => by
    simp [erase, valTy, baseV] at h
termination_by T v => (sizeOf v, sizeOf T)
decreasing_by all_goals (simp_wf; omega)

/-- `ofTy_of_valTy_erase` of the components of a tuple, of the types of the parameters `ps`. -/
theorem ofTys_of_valTys_erase : ∀ (ps : List Param) (xs : List Value),
    valTys cs ss (erase_params ps) xs = true → OfTys cs ss ps xs
  | [], [], _ => .nil
  | [], _ :: _, h => by simp [erase_params, valTys] at h
  | .Param _ _ :: _, [], h => by simp [erase_params, valTys] at h
  | .Param _ T :: ps, x :: xs, h => by
    simp only [erase_params, valTys, Bool.and_eq_true] at h
    exact .cons (ofTy_of_valTy_erase T x h.1) (ofTys_of_valTys_erase ps xs h.2)
termination_by ps xs => (sizeOf xs, sizeOf ps)
decreasing_by all_goals (simp_wf; omega)

/-- `ofTy_of_valTy_erase` of the fields of a constructor, where the type arguments are those of
`σ`. -/
theorem ofTys_fields (σ : List (Id × Ty)) : ∀ (fs : List Param) (xs : List Value),
    valTys cs ss (erase_all ((param_types fs).map
      (esubst fun x => (eraseSub σ).lookup x))) xs = true → OfTys cs ss (substParams σ fs) xs
  | [], [], _ => .nil
  | [], _ :: _, h => by simp [param_types, valTys] at h
  | .Param _ _ :: _, [], h => by simp [param_types, valTys] at h
  | .Param _ T :: fs, x :: xs, h => by
    simp only [param_types, List.map_cons, erase_all_cons, valTys, Bool.and_eq_true] at h
    simp only [substParams]
    refine .cons (ofTy_of_valTy_erase _ x ?_) (ofTys_fields σ fs xs h.2)
    rw [← erase_tsubst_substTy]
    exact h.1
termination_by fs xs => (sizeOf xs, sizeOf fs)
decreasing_by all_goals (simp_wf; omega)

/-- `ofTy_of_valTy_erase` of the elements of a set. -/
theorem ofTy_all (A : Ty) : ∀ (xs : List Value), valAll cs ss (erase A) xs = true →
    ∀ x ∈ xs, OfTy cs ss A x
  | [], _, _, hx => by cases hx
  | y :: xs, h, x, hx => by
    simp only [valAll, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hx with he | hx
    · rw [he]; exact ofTy_of_valTy_erase A y h.1
    · exact ofTy_all A xs h.2 x hx
termination_by xs => (sizeOf xs, sizeOf A)
decreasing_by all_goals (simp_wf; omega)

/-- `ofTy_of_valTy_erase` of the elements of a bag. -/
theorem ofTy_bag (A : Ty) : ∀ (xs : List BagEntry), valBag cs ss (erase A) xs = true →
    ∀ x k, BagEntry.BagEntry x k ∈ xs → OfTy cs ss A x
  | [], _, _, _, hx => by cases hx
  | .BagEntry y n :: xs, h, x, k, hx => by
    simp only [valBag, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hx with he | hx
    · simp only [BagEntry.BagEntry.injEq] at he
      rw [he.1]; exact ofTy_of_valTy_erase A y h.1
    · exact ofTy_bag A xs h.2 x k hx
termination_by xs => (sizeOf xs, sizeOf A)
decreasing_by all_goals (simp_wf; omega)

/-- `ofTy_of_valTy_erase` of the keys and values of a map. -/
theorem ofTy_map (K V : Ty) : ∀ (es : List MapEntry), valMap cs ss (erase K) (erase V) es = true →
    (∀ k w, MapEntry.MapEntry k w ∈ es → OfTy cs ss K k) ∧
      (∀ k w, MapEntry.MapEntry k w ∈ es → OfTy cs ss V w)
  | [], _ => ⟨fun _ _ h => (by cases h), fun _ _ h => (by cases h)⟩
  | .MapEntry a b :: es, h => by
    simp only [valMap, Bool.and_eq_true] at h
    have ha := ofTy_of_valTy_erase K a h.1.1
    have hb := ofTy_of_valTy_erase V b h.1.2
    have ih := ofTy_map K V es h.2
    refine ⟨fun k w hm => ?_, fun k w hm => ?_⟩
    · rcases List.mem_cons.mp hm with he | hm
      · cases he; exact ha
      · exact ih.1 k w hm
    · rcases List.mem_cons.mp hm with he | hm
      · cases he; exact hb
      · exact ih.2 k w hm
termination_by es => (sizeOf es, sizeOf K + sizeOf V)
decreasing_by all_goals (simp_wf; omega)
end

end

/-! ## Related values are values of their types -/

section
variable {Ws : Oracle → Prop} {O : Oracle} {P : Program}

/-- Values that the typed relation relates at the erasure of a type are values of that type. -/
theorem ofTy_of_tr_erase {T : Ty} {v w : Value} (h : TR Ws P (erase T) v w) :
    OfTy (pCs P) (pSs P) T v :=
  ofTy_of_valTy_erase T v (tr_valTy h)

end

end Inox.Joined
