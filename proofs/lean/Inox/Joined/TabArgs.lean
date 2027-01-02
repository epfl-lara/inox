/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.GuardTab
import all Inox.Semantics

@[expose] public section

/-!
# Maps over finite keys that are lowered to tables of the same lookups

A map whose keys are Booleans or bit-vectors (`finTag`) is lowered to a table: a map whose keys are
all the values of the lowered type of keys (`tabAt`). The semantics compares such maps key by key
(`canonK`), so that two of them may be equal while their entries differ. Here: maps that are lowered
to tables that look up values of the same normal form at each key of the table are equal for the
semantics (`vk_tab_canonK`), where their values hold no such maps.
-/

namespace Inox.Joined

open Inox.Semantics Inox.Bridge Inox.Lowered
open Inox.Encoded (IsPrim)

/-- Maps over Booleans or bit-vectors of one type that look up values of the same normal form for
`canonK` at each key of the type have the same normal form: the converse of `mget_canonK_fin`. -/
theorem canonK_fin_of_mget {k t k' t' : Ty} {xs ys : List MapEntry} {d e : Value}
    (hk : finTag (erase k) = true) (he : erase k' = erase k)
    (h : ∀ κ ∈ tagKeys (erase k), canonK (mget xs d κ) = canonK (mget ys e κ)) :
    canonK (.MapV k t xs d) = canonK (.MapV k' t' ys e) := by
  refine (canonK_map_fin hk he).mpr fun κ hκ => ?_
  have hp := tagKeys_prim hκ
  have h1 : canonK κ = κ := by cases κ <;> simp_all [IsPrim, canonK]
  have h2 := h κ hκ
  rw [← mgetK_prim hp, ← mgetK_prim hp] at h2
  rw [lookupC_clsK, lookupC_clsK]
  simpa only [mgetK, h1] using h2

/-- The keys of a table are primitive values. -/
theorem tabAt_prims {A : Option Ty} {k : LK} {L : List Value} (h : Inox.Lowered.tabAt A k = some L) :
    ∀ a ∈ L, IsPrim a = true := by
  simp only [Inox.Lowered.tabAt] at h
  split at h
  · cases h
    exact fun a ha => Inox.Lowered.tabAt_prim (A := A) (k := k) (by simp [Inox.Lowered.tabAt, *]) ha
  · cases h

/-- Where maps are tables, their stored keys are of a type of `finTag` and their kind of keys is one
of tables. -/
theorem tabAt_finTag {A : Ty} {k : LK} {L : List Value} (h : Inox.Lowered.tabAt (some A) k = some L) :
    finTag (erase A) = true ∧ k.isTab = true ∧ L = k.tabKeys := by
  simp only [Inox.Lowered.tabAt] at h
  split at h
  · next ht =>
    cases h
    simp only [tabAtB, Option.any_some, Bool.and_eq_true] at ht
    exact ⟨ht.1, ht.2, rfl⟩
  · cases h


/-! ## A normal form of arguments that reads tables by their lookups -/

/-- The normal form of a table over the keys `L`: the normal forms of what it looks up at them. Other
values are read by `canonD`. -/
noncomputable def tabNF (L : List Value) : Value → Value
  | .MapV _ _ es d => .TupleV (L.map fun κ => canonD (mget es d κ))
  | v => canonD v

/-- The normal form of a lowered argument for an argument of the type `T` of the input: by the
lookups at the lowered keys where `T` is a type of maps that are lowered to tables (`tabKeyOf`),
and by `canonD` otherwise. -/
noncomputable def canonA (T : Ty) (v : Value) : Value :=
  match tabKeyOf T with
  | some A => tabNF (lowTagKeys A) v
  | none => canonD v

/-- `canonA` position by position, by `canonD` past the types. -/
noncomputable def canonAs : List Ty → List Value → List Value
  | T :: Ts, v :: vs => canonA T v :: canonAs Ts vs
  | [], vs => canonDs vs
  | _ :: _, [] => []

theorem canonA_refine (x : Id) (T : Ty) (q : Expr) (v : Value) :
    canonA (.RefinementType x T q) v = canonA T v := by
  simp only [canonA, tabKeyOf]

theorem canonA_none {T : Ty} (h : tabKeyOf T = none) (v : Value) : canonA T v = canonD v := by
  simp only [canonA, h]

theorem canonD_mapV {A B : Ty} {es : List MapEntry} {d v : Value}
    (h : canonD (.MapV A B es d) = canonD v) : ∃ A' B' es' d', v = .MapV A' B' es' d' := by
  cases v <;> simp [canonD] at h
  exact ⟨_, _, _, _, rfl⟩

/-- Values of the same normal form `canonD` have the same normal form `tabNF`. -/
theorem tabNF_of_canonD (L : List Value) {u v : Value} (h : canonD u = canonD v) : tabNF L u = tabNF L v := by
  cases u with
  | MapV A B es d =>
    obtain ⟨A', B', es', d', rfl⟩ := canonD_mapV h
    simp only [tabNF, Value.TupleV.injEq, List.map_inj_left]
    exact fun κ _ => mget_canonD h κ
  | _ =>
    cases v with
    | MapV A B es d => obtain ⟨_, _, _, _, h'⟩ := canonD_mapV h.symm; cases h'
    | _ => exact h

theorem canonA_of_canonD (T : Ty) {u v : Value} (h : canonD u = canonD v) : canonA T u = canonA T v := by
  unfold canonA; split
  · exact tabNF_of_canonD _ h
  · exact h

theorem canonAs_of_canonDs : ∀ (Ts : List Ty) {us vs : List Value}, canonDs us = canonDs vs →
    canonAs Ts us = canonAs Ts vs
  | [], _, _, h => by simpa only [canonAs] using h
  | _ :: _, [], [], _ => rfl
  | T :: Ts, u :: us, v :: vs, h => by
    simp only [canonDs, List.cons.injEq] at h
    simp only [canonAs, canonA_of_canonD T h.1, canonAs_of_canonDs Ts h.2]
  | _ :: _, [], _ :: _, h | _ :: _, _ :: _, [], h => by simp [canonDs] at h

/-- Past types of no tables, `canonAs` is `canonDs`. -/
theorem canonAs_none : ∀ {Ts : List Ty}, (∀ T ∈ Ts, tabKeyOf T = none) → ∀ vs : List Value,
    canonAs Ts vs = canonDs vs
  | [], _, _ => rfl
  | _ :: _, _, [] => rfl
  | T :: Ts, h, v :: vs => by
    simp only [canonAs, canonDs, canonA_none (h T (.head _)),
      canonAs_none (fun U hU => h U (.tail _ hU)) vs]

theorem canonAs_length : ∀ {Ts : List Ty} {us vs : List Value}, canonAs Ts us = canonAs Ts vs →
    us.length = vs.length
  | [], us, vs, h => by
    simp only [canonAs] at h
    induction us generalizing vs with
    | nil => cases vs <;> simp_all [canonDs]
    | cons u us ih =>
      cases vs with
      | nil => simp [canonDs] at h
      | cons v vs =>
        simp only [canonDs, List.cons.injEq] at h
        simp only [List.length_cons, ih _ h.2]
  | _ :: _, [], [], _ => rfl
  | _ :: _, _ :: _, _ :: _, h => by
    simp only [canonAs, List.cons.injEq] at h
    simp only [List.length_cons, canonAs_length h.2]
  | _ :: _, [], _ :: _, h | _ :: _, _ :: _, [], h => by simp [canonAs] at h

/-- A closure is the only value of the normal form `tabNF` of a closure. -/
theorem eq_clo_of_tabNF {L : List Value} {v : Value} {ps : List Param} {b : Expr} {e : Env}
    (h : tabNF L v = tabNF L (.ClosureV ps b e)) : v = .ClosureV ps b e := by
  cases v <;> simp_all [tabNF, canonD]

theorem eq_clo_of_canonA {T : Ty} {v : Value} {ps : List Param} {b : Expr} {e : Env}
    (h : canonA T v = canonA T (.ClosureV ps b e)) : v = .ClosureV ps b e := by
  unfold canonA at h; split at h
  · exact eq_clo_of_tabNF h
  · exact eq_clo_of_canonD h.symm

/-- `canonDs_sameArgs` for `canonAs`. -/
theorem canonAs_sameArgs : ∀ {Ts : List Ty} {us vs ws : List Value}, canonAs Ts us = canonAs Ts vs →
    List.Forall₂ SameArg vs ws → ∃ us', List.Forall₂ SameArg us us' ∧ canonAs Ts us' = canonAs Ts ws
  | [], us, vs, ws, h, hs => by
    simp only [canonAs] at h ⊢
    exact canonDs_sameArgs h hs
  | _ :: _, [], [], _, _, .nil => ⟨[], .nil, rfl⟩
  | T :: Ts, u :: _, _ :: _, w :: _, h, .cons h' hs' => by
    simp only [canonAs, List.cons.injEq] at h
    obtain ⟨us', h1, h2⟩ := canonAs_sameArgs h.2 hs'
    rcases h' with rfl | ⟨g, ps, qs, j, rfl, rfl, hp⟩
    · exact ⟨u :: us', .cons (.inl rfl) h1, by simp only [canonAs, h.1, h2]⟩
    · obtain rfl : u = mkClo g ps j := eq_clo_of_canonA (by simpa only [mkClo] using h.1)
      exact ⟨mkClo g qs j :: us', .cons (.inr ⟨g, ps, qs, j, rfl, rfl, hp⟩) h1, by
        simp only [canonAs, h2]⟩
  | _ :: _, [], _ :: _, _, h, _ | _ :: _, _ :: _, [], _, h, _ => by simp [canonAs] at h

theorem qArgsT_nil {D : List Data} {S : List Id} : ∀ {Ts' : List Ty}, qArgsT D S [] Ts' = true →
    ∀ T ∈ Ts', qArg S T = true ∧ finFreeD D T = true
  | [], _, _, h => by cases h
  | U :: Us, hq, T, hT => by
    simp only [qArgsT, qArgT, Option.bind_none, Bool.and_eq_true, Bool.or_eq_true] at hq
    rcases List.mem_cons.mp hT with rfl | hT
    · refine ⟨hq.1.1, ?_⟩
      rcases hq.1.2 with h | h
      · exact h
      · cases T <;> simp at h
    · exact qArgsT_nil hq.2 T hT

/-- The values that the keys of a type of keys of tables are lowered to are values of the lowered type
of the keys. -/
theorem mem_lowKeyTy_of_lowTagKeys {A : Ty} {κ : Value} (h : κ ∈ lowTagKeys A) :
    κ ∈ tagKeys (lowKeyTy A) := by
  cases A <;> try exact h
  · exact Inox.Lowered.mem_tagKeys_fp.mpr (.inl h)
  · have e : tagKeys (lowKeyTy .RoundingModeType) =
        lowTagKeys .RoundingModeType ++ [5, 6, 7].map (Value.BVV false 3) := rfl
    rw [e]; exact List.mem_append_left _ h

section
variable [Inox.Bridge.FunTyping]

/-- Values of the query of a type of `qArgT` for the type `T` of the input that are the same values of
Logos have the same normal form `canonA`. -/
theorem trV_canonA {D : List Data} (hD : DataOk D) {S : List Id} (hS : S.all (foData D S) = true)
    {T : Ty} {T' : Ty} (hq : qArgT D S (some T) T' = true) {v v' : Value} (h1 : HasV D v T')
    (h2 : HasV D v' T') (h : trV D v = trV D v') : canonA T v = canonA T v' := by
  simp only [qArgT, Bool.and_eq_true, Bool.or_eq_true, Option.bind_some] at hq
  obtain ⟨hq, hf | ht⟩ := hq
  · exact canonA_of_canonD T ((trV_canonD hD h1 h2 (foV_qArg hD hS v T' hq h1)
      (foV_qArg hD hS v' T' hq h2) (noFin_hasV hf h1) (noFin_hasV hf h2)).mp h)
  have hk := (trV_canonK hD h1 h2 (foV_qArg hD hS v T' hq h1) (foV_qArg hD hS v' T' hq h2)).mp h
  split at ht
  · next K V A hA =>
    simp only [Bool.and_eq_true] at ht
    obtain ⟨⟨he, hfin⟩, hfV⟩ := ht
    obtain rfl := Inox.Lowered.tyEq_eq _ _ _ he
    cases v <;> simp only [HasV] at h1
    cases v' <;> simp only [HasV] at h2
    rename_i A1 B1 es d A2 B2 es' d'
    obtain ⟨eA1, -, -, -, -, hd1, hes1⟩ := h1
    obtain ⟨eA2, -, -, -, -, hd2, hes2⟩ := h2
    have hm := mget_canonK_fin (by rw [eA1]; exact hfin) (eA2.trans eA1.symm) hk
    simp only [canonA, hA, tabNF, Value.TupleV.injEq, List.map_inj_left]
    intro κ hκ
    have hκ := mem_lowKeyTy_of_lowTagKeys hκ
    rw [← eA1] at hκ
    have := hm κ hκ
    rwa [canonK_eq_canonD (noFin_hasV hfV (hasV_mget hd1 hes1 κ)),
      canonK_eq_canonD (noFin_hasV hfV (hasV_mget hd2 hes2 κ))] at this
  · cases ht

/-- `trV_canonA` position by position: arguments of the types `Ts'` of `qArgsT` for the types `Ts` of
the input that are the same values of Logos have the same normal forms `canonAs`. -/
theorem trVs_canonAs {D : List Data} (hD : DataOk D) {S : List Id} (hS : S.all (foData D S) = true) :
    ∀ (Ts : List Ty) (vs vs' : List Value) (Ts' : List Ty), qArgsT D S Ts Ts' = true →
      HasVs D vs Ts' → HasVs D vs' Ts' → vs.map (trV D) = vs'.map (trV D) → canonAs Ts vs = canonAs Ts vs'
  | [], vs, vs', Ts', hq, h1, h2, h => by
    simp only [canonAs]
    exact trVs_canonDs hD hS vs vs' Ts' (fun T hT => (qArgsT_nil hq T hT).1)
      (fun T hT => (qArgsT_nil hq T hT).2) h1 h2 h
  | T :: Ts, [], [], Ts', _, _, _, _ => rfl
  | T :: Ts, v :: vs, v' :: vs', T' :: Ts', hq, h1, h2, h => by
    simp only [qArgsT, Bool.and_eq_true] at hq
    simp only [HasVs] at h1 h2
    simp only [List.map_cons, List.cons.injEq] at h
    simp only [canonAs, trV_canonA hD hS hq.1 h1.1 h2.1 h.1,
      trVs_canonAs hD hS Ts vs vs' Ts' hq.2 h1.2 h2.2 h.2]
  | _ :: _, [], _ :: _, _, _, _, _, h | _ :: _, _ :: _, [], _, _, _, _, h => by simp at h
  | _ :: _, _ :: _, _ :: _, [], _, h1, _, _ => by simp [HasVs] at h1

end


/-- The kind of a type of keys of `argL` over Booleans or bit-vectors is a kind of keys of tables, whose
keys of the type are lowered to keys of the table. -/
theorem valK_tab {S : List Id} {I : Insts} {τ : List (Id × Id)} {ds : Insts} {fo : Ty → Bool}
    {K : CMap} {C : Codes} : ∀ {A : Ty}, finTag (erase A) = true → argL S I τ ds fo A = true →
    Inox.Lowered.tabAt (some (erase A)) (valK τ ds A) = some (valK τ ds A).tabKeys ∧
      ∀ κ ∈ tagKeys (erase A), ∃ κ', ∀ CT : DCodes, Own.VK K C (valK τ ds A) κ κ' CT
  | .BooleanType, _, _ => by
    refine ⟨by simp [Inox.Lowered.tabAt, tabAtB, erase, finTag, valK, LK.isTab], fun κ hκ => ⟨κ, fun CT => ?_⟩⟩
    simp only [erase, tagKeys, List.mem_cons, List.not_mem_nil, or_false] at hκ
    simp only [valK, Own.VK]
    rcases hκ with rfl | rfl <;> simp
  | .BVType sg w, _, hA => by
    simp only [argL, decide_eq_true_eq] at hA
    refine ⟨by cases sg <;> simp [Inox.Lowered.tabAt, tabAtB, erase, finTag, valK, LK.isTab, hA], fun κ hκ => ?_⟩
    simp only [erase, tagKeys, List.mem_map, List.mem_range] at hκ
    obtain ⟨i, hi, rfl⟩ := hκ
    have hok : BvOk w (Int.ofNat i) := ⟨hA, by simp, by simp only [Int.ofNat_eq_natCast]; exact_mod_cast hi⟩
    cases sg
    · exact ⟨_, fun CT => by simp only [valK]; exact ⟨⟨_, rfl, hok⟩, rfl⟩⟩
    · exact ⟨.BVV false w (Int.ofNat i), fun CT => by simp only [valK]; exact ⟨_, rfl, rfl, hok⟩⟩
  | .CharType, _, _ => by
    refine ⟨by simp [Inox.Lowered.tabAt, tabAtB, erase, finTag, valK, LK.isTab], fun κ hκ => ?_⟩
    simp only [erase, tagKeys, List.mem_map, List.mem_range] at hκ
    obtain ⟨i, hi, rfl⟩ := hκ
    have hok : BvOk 16 (Int.ofNat i) := ⟨by decide, by simp, by simp only [Int.ofNat_eq_natCast]; norm_num; omega⟩
    exact ⟨.BVV false 16 (Int.ofNat i), fun CT => by simp only [valK]; exact ⟨_, rfl, rfl, hok⟩⟩
  | .RoundingModeType, _, _ => by
    refine ⟨by simp [Inox.Lowered.tabAt, tabAtB, erase, finTag, valK, LK.isTab], fun κ hκ => ?_⟩
    simp only [erase, tagKeys, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
      or_false] at hκ
    obtain ⟨m, rfl⟩ : ∃ m, κ = .RoundingModeV m := by
      rcases hκ with rfl | rfl | rfl | rfl | rfl <;> exact ⟨_, rfl⟩
    exact ⟨.BVV false 3 (rmCode m), fun CT => by simp only [valK]; exact ⟨m, rfl, rfl⟩⟩
  | .FPType e s, hf, _ => by
    have hes : 1 ≤ e ∧ 2 ≤ s := by simpa [erase, finTag] using hf
    refine ⟨by simp [Inox.Lowered.tabAt, tabAtB, erase, finTag, valK, LK.isTab, hes.1, hes.2],
      fun κ hκ => ?_⟩
    simp only [erase, tagKeys, KeyCount.fpKeys, List.mem_map] at hκ
    obtain ⟨x, hx, rfl⟩ := hκ
    obtain ⟨h0, h1, hc⟩ := (KeyCount.mem_fpBits hes.1 hes.2).mp hx
    exact ⟨.BVV false (e + s) x, fun CT => by
      simp only [valK]; exact ⟨x, rfl, rfl, ⟨h0, by rwa [← pow2_eq (by omega)]⟩, hc⟩⟩
  | .RefinementType _ T _, hf, hA => by
    simp only [erase_refinement] at hf ⊢
    simp only [argL] at hA
    simpa only [valK] using valK_tab (K := K) (C := C) hf hA
  | .IntegerType, hf, _ | .UnitType, hf, _ | .RealType, hf, _ | .StringType, hf, _
  | .TypeParameter _, hf, _ | .TupleType _, hf, _
  | .SetType _, hf, _ | .MapType _ _, hf, _ | .ADTType _ _, hf, _ | .BagType _, hf, _
  | .FunctionType _ _, hf, _ | .PropType, hf, _ | .PiType _ _, hf, _ | .SigmaType _ _, hf, _ => by
    simp [erase, finTag] at hf


/-- The keys of the tables of the kind of a type of keys over Booleans or bit-vectors are the values
of its lowered type. -/
theorem tabKeys_valK {τ : List (Id × Id)} {ds : Insts} : ∀ {A : Ty}, finTag (erase A) = true →
    (valK τ ds A).tabKeys = lowTagKeys (erase A)
  | .BooleanType, _ => rfl
  | .BVType sg w, _ => by cases sg <;> rfl
  | .CharType, _ | .RoundingModeType, _ | .FPType _ _, _ => rfl
  | .RefinementType _ T _, hf => by
    simp only [erase_refinement] at hf ⊢
    simpa only [valK] using tabKeys_valK hf
  | .IntegerType, hf | .UnitType, hf | .RealType, hf | .StringType, hf
  | .TypeParameter _, hf | .TupleType _, hf
  | .SetType _, hf | .MapType _ _, hf | .ADTType _ _, hf | .BagType _, hf
  | .FunctionType _ _, hf | .PropType, hf | .PiType _ _, hf | .SigmaType _ _, hf => by
    simp [erase, finTag] at hf


/-- Maps over Booleans or bit-vectors whose keys are of `argL` are tables (`tabAtB`). -/
theorem tabAtB_valK {S : List Id} {I : Insts} {τ : List (Id × Id)} {ds : Insts} {fo : Ty → Bool} :
    ∀ {A : Ty}, finTag (erase A) = true → argL S I τ ds fo A = true →
      tabAtB (some (erase A)) (valK τ ds A) = true
  | .BooleanType, _, _ => by simp [tabAtB, erase, finTag, valK, LK.isTab]
  | .BVType sg w, _, hA => by
    simp only [argL, decide_eq_true_eq] at hA
    cases sg <;> simp [tabAtB, erase, finTag, valK, LK.isTab, hA]
  | .CharType, _, _ | .RoundingModeType, _, _ => by simp [tabAtB, erase, finTag, valK, LK.isTab]
  | .FPType e s, hf, _ => by
    have hes : 1 ≤ e ∧ 2 ≤ s := by simpa [erase, finTag] using hf
    simp [tabAtB, erase, finTag, valK, LK.isTab, hes.1, hes.2]
  | .RefinementType _ T _, hf, hA => by
    simp only [erase_refinement] at hf ⊢
    simp only [argL] at hA
    simpa only [valK] using tabAtB_valK hf hA
  | .IntegerType, hf, _ | .UnitType, hf, _ | .RealType, hf, _ | .StringType, hf, _
  | .TypeParameter _, hf, _ | .TupleType _, hf, _
  | .SetType _, hf, _ | .MapType _ _, hf, _ | .ADTType _ _, hf, _ | .BagType _, hf, _
  | .FunctionType _ _, hf, _ | .PropType, hf, _ | .PiType _ _, hf, _ | .SigmaType _ _, hf, _ => by
    simp [erase, finTag] at hf

/-- What `Link.argT` checks. -/
theorem argT_spec {L : Link} {R : InputRead} {A B : Ty} (h : L.argT R A B = true) :
    finTag (erase A) = true ∧ L.argP R A = true ∧ L.argP R B = true ∧ R.fo B = true ∧
      foTy R.sorts (foSorts R.ctors R.sorts) (erase (.MapType A B)) = true := by
  simpa only [Link.argT, Bool.and_eq_true, and_assoc] using h

/-- Maps over Booleans or bit-vectors have no kind of `ekOf`: they are lowered to tables. -/
theorem ekOf_map_fin {τ : List (Id × Id)} {ds : Insts} {A B : Ty} (h : finTag (erase A) = true) :
    ekOf τ ds (.MapType A B) = none := by
  have hc : countless (erase A) = false := countless_of_finTag (by rw [erase_erase]; exact h)
  simp only [ekOf]
  split <;> simp_all


/-- Types of function values are lowered to no tables. -/
theorem tabKeyOf_fn : ∀ {T : Ty}, isFnTy T = true → tabKeyOf T = none
  | .RefinementType _ T _, h => by simp only [isFnTy] at h; simp only [tabKeyOf, tabKeyOf_fn h]
  | .FunctionType _ _, _ | .PiType _ _, _ => rfl
  | .MapType _ _, h | .IntegerType, h | .BooleanType, h | .UnitType, h | .CharType, h | .RealType, h
  | .StringType, h | .BVType _ _, h | .FPType _ _, h | .RoundingModeType, h | .TypeParameter _, h
  | .TupleType _, h | .SetType _, h | .ADTType _ _, h | .BagType _, h | .PropType, h
  | .SigmaType _ _, h => by simp [isFnTy] at h

/-- A value of the normal form `canonA` of a primitive value has its normal form `canonD`. -/
theorem canonD_of_canonA_prim {T : Ty} {x y : Value} (hy : IsPrim y = true)
    (h : canonA T x = canonA T y) : canonD x = canonD y := by
  unfold canonA at h
  split at h
  · cases x with
    | MapV A B es d => cases y <;> simp_all [tabNF, IsPrim, canonD]
    | _ => cases y <;> simp_all [tabNF, IsPrim, canonD]
  · exact h

theorem canonDs_of_canonAs_prims : ∀ {Ts : List Ty} {xs ys : List Value}, (∀ y ∈ ys, IsPrim y = true) →
    canonAs Ts xs = canonAs Ts ys → canonDs xs = canonDs ys
  | [], _, _, _, h => by simpa only [canonAs] using h
  | _ :: _, [], [], _, _ => rfl
  | T :: Ts, x :: xs, y :: ys, hp, h => by
    simp only [canonAs, List.cons.injEq] at h
    simp only [canonDs, canonD_of_canonA_prim (hp y (.head _)) h.1,
      canonDs_of_canonAs_prims (fun z hz => hp z (.tail _ hz)) h.2]
  | _ :: _, [], _ :: _, _, h | _ :: _, _ :: _, [], _, h => by simp [canonAs] at h


/-- Types of `qArgF` are of `qArgsT`, for any types of the input. -/
theorem qArgsT_of_qArgF {D : List Data} {S : List Id} : ∀ {Ts Ts' : List Ty},
    (∀ T ∈ Ts', qArgF D S T = true) → qArgsT D S Ts Ts' = true
  | _, [], _ => by cases ‹List Ty› <;> rfl
  | [], T' :: Ts', h => by
    have := qArgF_spec (h T' (.head _))
    simp only [qArgsT, qArgT, this.1, this.2, Bool.true_or, Bool.and_self, Bool.true_and]
    exact qArgsT_of_qArgF fun T hT => h T (.tail _ hT)
  | T :: Ts, T' :: Ts', h => by
    have := qArgF_spec (h T' (.head _))
    simp only [qArgsT, qArgT, this.1, this.2, Bool.true_or, Bool.and_self, Bool.true_and]
    exact qArgsT_of_qArgF fun T hT => h T (.tail _ hT)

theorem tabKeyOf_map_countless {A B : Ty} (h : countless (erase A) = true) :
    tabKeyOf (.MapType A B) = none := by
  simp [tabKeyOf, finTag_of_countless h]

end Inox.Joined

namespace Inox.Lowered.Own

open Inox.Semantics Inox.Joined
open Inox.Encoded (IsPrim)

variable {K : CMap} {C : Codes} {E : Id → Bool}

/-- The keys of tables are lowered injectively. -/
theorem vk_tab_inj {k : LK} (hk : k.isTab = true) {a b a' : Value} {CT CT' : DCodes}
    (h1 : VK K C k a a' CT) (h2 : VK K C k b a' CT') : a = b := by
  cases k <;> simp only [LK.isTab, Bool.false_eq_true] at hk <;> simp only [VK] at h1 h2
  · exact h1.2.symm.trans h2.2
  · exact h1.2.symm.trans h2.2
  all_goals first
    | (obtain ⟨x, rfl, rfl, -⟩ := h1
       obtain ⟨y, rfl, h, -⟩ := h2
       cases h
       rfl)
    | (obtain ⟨x, rfl, rfl⟩ := h1
       obtain ⟨y, rfl, h⟩ := h2
       rw [rmCode_inj (Value.BVV.inj h).2.2])

/-- Maps lowered to tables that look up values of the same normal form at each key of the table are
equal for the semantics (`canonK`), where their stored keys are of the type of the keys of the kind,
whose values are lowered to keys of the table (`hkeys`), and where the values that they look up at
these keys hold no maps over finite keys (`noFin`) and are of a first-order kind. -/
theorem vk_tab_canonK (hK : ∀ c tps d tps' c', K c tps = some c' → K d tps' = some c' → c = d)
    (hE : FoCtors E K.kinds) {A0 : Ty} {B0 : Option Ty} {k w : LK} {L : List Value}
    {CT CT' : DCodes} (hL : Inox.Lowered.tabAt (some A0) k = some L) (hw : foK E w = true)
    (hkeys : ∀ κ ∈ tagKeys (erase A0), ∃ κ', ∀ CT : DCodes, VK K C k κ κ' CT)
    {tA tB tA' tB' uA uB uA' uB' : Ty} {xs ys as bs : List MapEntry} {d e da db : Value}
    (h1 : VK K C (.mmap (some A0) B0 k w) (.MapV tA tB xs d) (.MapV uA uB as da) CT)
    (h2 : VK K C (.mmap (some A0) B0 k w) (.MapV tA' tB' ys e) (.MapV uA' uB' bs db) CT')
    (htx : erase tA = erase A0) (hty : erase tA' = erase A0)
    (fx : FoV (.MapV tA tB xs d)) (fy : FoV (.MapV tA' tB' ys e))
    (nx : ∀ κ ∈ tagKeys (erase A0), noFin (mget xs d κ) = true)
    (ny : ∀ κ ∈ tagKeys (erase A0), noFin (mget ys e κ) = true)
    (hc : ∀ κ' ∈ L, canonD (mget as da κ') = canonD (mget bs db κ')) :
    canonK (.MapV tA tB xs d) = canonK (.MapV tA' tB' ys e) := by
  obtain ⟨hfin, hkt, -⟩ := tabAt_finTag hL
  have hLp := tabAt_prims hL
  simp only [VK] at h1 h2
  have m1 := (tabRel_iff hLp).mp ((mapLooks_some hL).mp h1.2)
  have m2 := (tabRel_iff hLp).mp ((mapLooks_some hL).mp h2.2)
  refine canonK_fin_of_mget (by rw [htx]; exact hfin) (hty.trans htx.symm) fun κ hκ => ?_
  rw [htx] at hκ
  obtain ⟨κ', hk'⟩ := hkeys κ hκ
  have hκL : κ' ∈ L := vk_tab_mem hL (hk' CT)
  obtain ⟨a0, -, r1, r2⟩ := m1.1 κ' hκL
  obtain rfl := vk_tab_inj hkt r1 (hk' CT)
  obtain ⟨b0, -, s1, s2⟩ := m2.1 κ' hκL
  obtain rfl := vk_tab_inj hkt s1 (hk' CT')
  rw [canonK_eq_canonD (nx _ hκ), canonK_eq_canonD (ny _ hκ)]
  exact (vk_canonD hK hE hw r2 s2 (foV_mget fx _) (foV_mget fy _)).mpr (hc κ' hκL)

end Inox.Lowered.Own
