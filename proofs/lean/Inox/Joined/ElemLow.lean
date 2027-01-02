/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.Names
public import Inox.Lowered.RepK
public import Inox.PrimsDistinct
public import Inox.Joined.HasColls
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
# Lowering the values of first-order types

`lowC` lowers a value along its type, through the components of tuples, the elements of sets and
the entries of maps. A value of a type that has a kind (`ekOf`) is of that kind (`ek_has`), is
related by it to what it is lowered to (`ek_vk`), which is a value of the type that `lowTy` gives
(`ek_hasV`); and so is its normal form for the equality of the semantics (`Rep`), to which the
results of function values are lowered.
-/

namespace Inox.Joined

set_option linter.unusedSectionVars false

open Inox.Semantics Inox.Bridge Inox.Lowered Logos
open Inox.Simplified (OfTy OfTys)
open Inox.Encoded (IsPrim)

/-! ## Normal forms -/

theorem canonDs_idem_of {xs : List Value} (h : ∀ x ∈ xs, canonD (canonD x) = canonD x) :
    canonDs (canonDs xs) = canonDs xs := by
  simp only [canonDs_eq_map, List.map_map]
  exact List.map_congr_left h

theorem canonD_map_idem {A B : Ty} {es : List MapEntry} {d : Value}
    (hk : ∀ a b, MapEntry.MapEntry a b ∈ es → canonD (canonD a) = canonD a)
    (hw : ∀ a b, MapEntry.MapEntry a b ∈ es → canonD (canonD b) = canonD b)
    (hd : canonD (canonD d) = canonD d) :
    canonD (canonD (.MapV A B es d)) = canonD (.MapV A B es d) := by
  have he : canonD (.MapV A B es d) =
      .MapV .UnitType .UnitType (sortE (mapNF (canonDE es) (canonD d))) (canonD d) := by
    simp only [canonD]; rfl
  conv_lhs => rw [he]
  rw [canonD_map_cls]
  refine ⟨hd, fun v => ?_⟩
  generalize hN : sortE (mapNF (canonDE es) (canonD d)) = N
  have hm : ∀ κ x, MapEntry.MapEntry κ x ∈ N ↔
      canonD (clsVal d (Lowered.keyCls κ es)) = x ∧ x ≠ canonD d := fun κ x => by
    rw [← hN, (sortE_perm _).mem_iff, mem_mapNF, lookupC_cls]
  have hv : ∀ κ, canonD (canonD (clsVal d (Lowered.keyCls κ es))) = canonD (clsVal d (Lowered.keyCls κ es)) := by
    intro κ
    simp only [clsVal]
    cases hc : (Lowered.keyCls κ es).head? with
    | none => exact hd
    | some e =>
      obtain ⟨a, b⟩ := e
      exact hw a b (Lowered.mem_keyCls.mp (List.mem_of_mem_head? hc)).1
  -- the keys of the normal form are in normal form
  have hkey : ∀ κ x, MapEntry.MapEntry κ x ∈ N → canonD κ = κ := by
    intro κ x h
    obtain ⟨h1, h2⟩ := (hm κ x).mp h
    simp only [clsVal] at h1
    cases hc : (Lowered.keyCls κ es).head? with
    | none => rw [hc] at h1; exact absurd h1.symm h2
    | some e =>
      obtain ⟨a, b⟩ := e
      obtain ⟨h3, h4⟩ := Lowered.mem_keyCls.mp (List.mem_of_mem_head? hc)
      simp only [entryKey] at h4
      rw [← h4]; exact hk a b h3
  cases hc : (Lowered.keyCls v N).head? with
  | none =>
    simp only [clsVal, hc, Option.elim, hd]
    by_contra hne
    have := List.head?_eq_none_iff.mp hc
    have hmem : MapEntry.MapEntry v (canonD (clsVal d (Lowered.keyCls v es))) ∈ N :=
      (hm _ _).mpr ⟨rfl, fun e => hne e.symm⟩
    have : MapEntry.MapEntry v (canonD (clsVal d (Lowered.keyCls v es))) ∈ Lowered.keyCls v N :=
      Lowered.mem_keyCls.mpr ⟨hmem, hkey _ _ hmem⟩
    rw [List.head?_eq_none_iff.mp hc] at this
    cases this
  | some e =>
    obtain ⟨κ, x⟩ := e
    obtain ⟨h1, h2⟩ := Lowered.mem_keyCls.mp (List.mem_of_mem_head? hc)
    simp only [entryKey, hkey _ _ h1] at h2
    subst h2
    have h3 := ((hm _ _).mp h1).1
    simp only [clsVal, hc, Option.elim, entryVal] at h3 ⊢
    rw [← h3]
    exact hv κ

open Classical in
/-- A normal form is its own normal form. -/
theorem canonD_idem : ∀ v : Value, canonD (canonD v) = canonD v := by
  suffices h : ∀ s v, sizeOf v < s → canonD (canonD v) = canonD v from
    fun v => h _ v (Nat.lt_succ_self _)
  intro s
  induction s with
  | zero => intro v h; omega
  | succ s ih =>
    intro v hs
    cases v with
    | TupleV xs =>
      simp only [canonD, Value.TupleV.injEq]
      refine canonDs_idem_of fun x hx => ih x ?_
      have := List.sizeOf_lt_of_mem hx; simp only [Value.TupleV.sizeOf_spec] at hs; omega
    | ADTV c t xs =>
      simp only [canonD, Value.ADTV.injEq, true_and]
      refine canonDs_idem_of fun x hx => ih x ?_
      have := List.sizeOf_lt_of_mem hx; simp only [Value.ADTV.sizeOf_spec] at hs; omega
    | SetV A xs =>
      have hx : ∀ x ∈ xs, canonD (canonD x) = canonD x := fun x hx => ih x (by
        have := List.sizeOf_lt_of_mem hx; simp only [Value.SetV.sizeOf_spec] at hs; omega)
      have he : canonD (.SetV A xs) = .SetV .UnitType (sortV (canonDs xs).dedup) := by
        simp only [canonD]
      conv_lhs => rw [he]
      refine canonD_set_eq.mpr ⟨fun y hy => ?_, fun x hx' => ?_⟩
      · rw [mem_sortV, List.mem_dedup, canonDs_eq_map] at hy
        obtain ⟨x, hx', rfl⟩ := List.mem_map.mp hy
        exact ⟨x, hx', (hx x hx').symm⟩
      · refine ⟨canonD x, ?_, hx x hx'⟩
        rw [mem_sortV, List.mem_dedup, canonDs_eq_map]
        exact List.mem_map_of_mem hx'
    | MapV A B es d =>
      simp only [Value.MapV.sizeOf_spec] at hs
      refine canonD_map_idem (fun a b h => ih a ?_) (fun a b h => ih b ?_) (ih d (by omega)) <;>
      · have := List.sizeOf_lt_of_mem h; simp only [MapEntry.MapEntry.sizeOf_spec] at this; omega
    | _ => simp only [canonD]

/-- The entries of the normal form of a map are the normal forms of entries of the map. -/
theorem mem_canonE {es : List MapEntry} {d κ x : Value}
    (h : MapEntry.MapEntry κ x ∈ sortE (mapNF (canonDE es) (canonD d))) :
    ∃ a b, MapEntry.MapEntry a b ∈ es ∧ canonD a = κ ∧ canonD b = x := by
  rw [(sortE_perm _).mem_iff, mem_mapNF, lookupC_cls] at h
  obtain ⟨h1, h2⟩ := h
  simp only [clsVal] at h1
  cases hc : (Lowered.keyCls κ es).head? with
  | none => rw [hc] at h1; exact absurd h1.symm h2
  | some e =>
    obtain ⟨a, b⟩ := e
    obtain ⟨h3, h4⟩ := Lowered.mem_keyCls.mp (List.mem_of_mem_head? hc)
    exact ⟨a, b, h3, h4, by simpa only [hc, Option.elim, entryVal] using h1⟩

open Classical in
/-- A normal form of a first-order value is one. -/
theorem foV_canonD {v : Value} (h : FoV v) : FoV (canonD v) := by
  induction h with
  | prim h => rw [canonD_prim h]; exact .prim h
  | tuple _ ih =>
    simp only [canonD, canonDs_eq_map]
    exact .tuple fun x hx => by obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx; exact ih y hy
  | adt _ ih =>
    simp only [canonD, canonDs_eq_map]
    exact .adt fun x hx => by obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx; exact ih y hy
  | set _ ih =>
    simp only [canonD, canonDs_eq_map]
    refine .set fun x hx => ?_
    rw [mem_sortV, List.mem_dedup] at hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx; exact ih y hy
  | @map A B es d _ _ _ ihd ihk ihw =>
    simp only [canonD]
    have hm : ∀ a b, MapEntry.MapEntry a b ∈ sortE (mapNF (canonDE es) (canonD d)) →
        FoV a ∧ FoV b := fun a b h => by
      obtain ⟨a', b', h1, rfl, rfl⟩ := mem_canonE h
      exact ⟨ihk _ _ h1, ihw _ _ h1⟩
    exact .map ihd (fun a b h => (hm a b h).1) fun a b h => (hm a b h).2

/-! ## The values of a type and their normal forms -/

section Rep
variable {cs : List Constructor} {ss : List ADTSort}

/-- `y` is a value of the type `T` of the input, or the normal form of one. -/
def Rep (cs : List Constructor) (ss : List ADTSort) (T : Ty) (y : Value) : Prop :=
  ∃ x, OfTy cs ss T x ∧ (y = x ∨ y = canonD x)

theorem rep_self {T : Ty} {x : Value} (h : OfTy cs ss T x) : Rep cs ss T x := ⟨x, h, .inl rfl⟩

theorem rep_canon {T : Ty} {x : Value} (h : OfTy cs ss T x) : Rep cs ss T (canonD x) :=
  ⟨x, h, .inr rfl⟩

theorem rep_refine {x : Id} {T : Ty} {p : Expr} {y : Value}
    (h : Rep cs ss (.RefinementType x T p) y) : Rep cs ss T y := by
  obtain ⟨v, h, hy⟩ := h
  cases h with | refine h => exact ⟨v, h, hy⟩

/-- A value of a type of primitive values is its normal form. -/
theorem rep_prim {T : Ty} {y : Value} (h : Rep cs ss T y)
    (hT : ∀ x, OfTy cs ss T x → IsPrim x = true) : OfTy cs ss T y := by
  obtain ⟨v, h, hy⟩ := h
  rw [canonD_prim (hT v h), or_self] at hy
  exact hy ▸ h

theorem rep_set {A : Ty} {y : Value} (h : Rep cs ss (.SetType A) y) :
    ∃ A' ys, y = .SetV A' ys ∧ ∀ v ∈ ys, Rep cs ss A v := by
  classical
  obtain ⟨v, h, hy⟩ := h
  cases h with
  | @set _ A' xs h he hn =>
    rcases hy with rfl | rfl
    · exact ⟨_, _, rfl, fun v hv => rep_self (h v hv)⟩
    · simp only [canonD, canonDs_eq_map]
      refine ⟨_, _, rfl, fun v hv => ?_⟩
      rw [mem_sortV, List.mem_dedup] at hv
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hv
      exact rep_canon (h x hx)

theorem rep_map {A B : Ty} {y : Value} (h : Rep cs ss (.MapType A B) y) :
    ∃ A' B' es d, y = .MapV A' B' es d ∧ Rep cs ss B d ∧
      ∀ a b, MapEntry.MapEntry a b ∈ es → Rep cs ss A a ∧ Rep cs ss B b := by
  obtain ⟨v, h, hy⟩ := h
  cases h with
  | @map _ _ A' B' es d hk hw hd hA hB hn =>
    rcases hy with rfl | rfl
    · exact ⟨_, _, _, _, rfl, rep_self hd, fun a b h => ⟨rep_self (hk a b h), rep_self (hw a b h)⟩⟩
    · simp only [canonD]
      refine ⟨_, _, _, _, rfl, rep_canon hd, fun a b h => ?_⟩
      obtain ⟨a', b', h1, rfl, rfl⟩ := mem_canonE h
      exact ⟨rep_canon (hk _ _ h1), rep_canon (hw _ _ h1)⟩

theorem rep_tuple {Ts : List Ty} {y : Value} (h : Rep cs ss (.TupleType Ts) y) :
    ∃ ys, y = .TupleV ys ∧ List.Forall₂ (Rep cs ss) Ts ys := by
  obtain ⟨v, h, hy⟩ := h
  cases h with
  | @tuple _ vs h =>
    have key : ∀ {Ts : List Ty} {vs : List Value}, OfTys cs ss (Ts.map (Param.Param "")) vs →
        List.Forall₂ (Rep cs ss) Ts vs ∧ List.Forall₂ (Rep cs ss) Ts (canonDs vs) := by
      intro Ts
      induction Ts with
      | nil => intro vs h; cases h; exact ⟨.nil, .nil⟩
      | cons T Ts ih =>
        intro vs h
        cases h with
        | cons h hs => exact ⟨.cons (rep_self h) (ih hs).1, .cons (rep_canon h) (ih hs).2⟩
    rcases hy with rfl | rfl
    · exact ⟨_, rfl, (key h).1⟩
    · exact ⟨_, by simp only [canonD], (key h).2⟩

/-- The values of a dependent tuple type are those of the tuple type of its components. -/
theorem ofTy_sigma_tuple {ps : List Param} {U : Ty} {v : Value} :
    OfTy cs ss (.SigmaType ps U) v ↔ OfTy cs ss (.TupleType (param_types ps ++ [U])) v := by
  have key : ∀ {ps : List Param} {vs : List Value}, OfTys cs ss (ps ++ [.Param "" U]) vs ↔
      OfTys cs ss ((param_types ps ++ [U]).map (Param.Param "")) vs := by
    intro ps
    induction ps with
    | nil => intro vs; exact Iff.rfl
    | cons p ps ih =>
      intro vs
      cases p
      constructor
      · intro h; cases h with | cons h hr => exact .cons h (ih.mp hr)
      · intro h; cases h with | cons h hr => exact .cons h (ih.mpr hr)
  constructor
  · intro h; cases h with | sigma h => exact .tuple (key.mp h)
  · intro h; cases h with | tuple h => exact .sigma (key.mpr h)

theorem rep_sigma {ps : List Param} {U : Ty} {y : Value} (h : Rep cs ss (.SigmaType ps U) y) :
    ∃ ys, y = .TupleV ys ∧ List.Forall₂ (Rep cs ss) (param_types ps ++ [U]) ys :=
  let ⟨v, h, hy⟩ := h
  rep_tuple ⟨v, ofTy_sigma_tuple.mp h, hy⟩

/-- Values of one type are all of those that the equality of the semantics compares as values, or
none is. -/
theorem eqPrim_ofTy : ∀ {T : Ty} {x y : Value}, OfTy cs ss T x → OfTy cs ss T y →
    Inox.Simplified.eqPrim x = true → Inox.Simplified.eqPrim y = true
  | .RefinementType _ T _, x, y, hx, hy, h => by
    cases hx with | refine hx => cases hy with | refine hy => exact eqPrim_ofTy hx hy h
  | .IntegerType, _, _, hx, hy, h | .BooleanType, _, _, hx, hy, h | .RealType, _, _, hx, hy, h
  | .StringType, _, _, hx, hy, h | .BVType _ _, _, _, hx, hy, h
  | .TypeParameter _, _, _, hx, hy, h | .CharType, _, _, hx, hy, h | .UnitType, _, _, hx, hy, h
  | .FPType _ _, _, _, hx, hy, h | .RoundingModeType, _, _, hx, hy, h
  | .TupleType _, _, _, hx, hy, h | .SetType _, _, _, hx, hy, h | .MapType _ _, _, _, hx, hy, h
  | .BagType _, _, _, hx, hy, h | .FunctionType _ _, _, _, hx, hy, h
  | .ADTType _ _, _, _, hx, hy, h | .PropType, _, _, hx, hy, h | .PiType _ _, _, _, hx, hy, h
  | .SigmaType _ _, _, _, hx, hy, h => by
    cases hx; first | (simp [Inox.Simplified.eqPrim] at h; done) | (cases hy; rfl)

/-- Values of one type that are distinct where all are compared as values are distinct where they
are primitive. -/
theorem prims_distinct_ofTy {T : Ty} {xs : List Value} (hx : ∀ x ∈ xs, OfTy cs ss T x)
    (hn : (∀ x ∈ xs, Inox.Simplified.eqPrim x = true) → xs.Nodup) : prims_distinct xs = true := by
  by_cases h : ∃ x ∈ xs, Inox.Simplified.eqPrim x = true
  · obtain ⟨x, hm, h⟩ := h
    have := hn fun y hy => eqPrim_ofTy (hx x hm) (hx y hy) h
    exact (prims_distinct_iff xs).mpr
      (List.Pairwise.imp (fun {a b} (h : a ≠ b) (_ : eq_prim a = true) => h)
        (List.nodup_iff_pairwise_ne.mp this))
  · refine (prims_distinct_iff xs).mpr
      (List.pairwise_iff_forall_sublist.mpr fun {a b} hs ha => ?_)
    refine absurd ⟨a, hs.subset (by simp), ?_⟩ h
    cases a <;> simp_all [eq_prim, Inox.Simplified.eqPrim]

end Rep

/-! ## What values are lowered to -/

/-- A map is related, by its lookups, to that of its entries lowered by functions that its keys and
its values are related by. -/
theorem lookRel_map {Rk Rw : Value → Value → Prop} (hk : KeepsD Rk) {la lb : Value → Value}
    {es : List MapEntry} {d : Value}
    (h : ∀ a b, MapEntry.MapEntry a b ∈ es → FoV a ∧ Rk a (la a) ∧ Rw b (lb b)) (hd : Rw d (lb d)) :
    LookRel Rk Rw es d (es.map fun e => .MapEntry (la (entryKey e)) (lb (entryVal e))) (lb d) := by
  have key : ∀ {a}, FoV a → Rk a (la a) →
      mget (es.map fun e => .MapEntry (la (entryKey e)) (lb (entryVal e))) (lb d) (la a) =
        lb (mget es d a) := by
    intro a fa ra
    have hcls : Lowered.keyCls (canonD (la a))
        (es.map fun e => MapEntry.MapEntry (la (entryKey e)) (lb (entryVal e))) =
        (Lowered.keyCls (canonD a) es).map fun e => .MapEntry (la (entryKey e)) (lb (entryVal e)) := by
      simp only [Lowered.keyCls, List.filter_map]
      congr 1
      refine List.filter_congr fun e he => ?_
      obtain ⟨b, w⟩ := e
      obtain ⟨fb, rb, -⟩ := h b w he
      simp only [Function.comp, entryKey]
      exact decide_eq_decide.mpr (hk _ _ _ _ fb fa rb ra).symm
    simp only [mget, clsVal, hcls, List.head?_map]
    cases (Lowered.keyCls (canonD a) es).head? <;> rfl
  have hval : ∀ a, Rw (mget es d a) (lb (mget es d a)) := fun a => by
    rcases mget_mem es d a with he | ⟨b, hb, -⟩
    · rw [he]; exact hd
    · exact (h _ _ hb).2.2
  refine ⟨hd, fun a ha _ => ?_, fun a' ha => ?_, fun a' b' hm => ?_⟩
  · obtain ⟨w, hm⟩ := entryKeys_mem ha
    obtain ⟨fa, ra, -⟩ := h a w hm
    exact ⟨la a, ra, by rw [key fa ra]; exact hval a⟩
  · obtain ⟨w, hm⟩ := entryKeys_mem ha
    obtain ⟨⟨a, b⟩, hab, he⟩ := List.mem_map.mp hm
    cases he
    obtain ⟨fa, ra, -⟩ := h a b hab
    exact ⟨a, fa, ra, by
      show Rw (mget es d a) (mget _ _ (la a))
      rw [key fa ra]; exact hval a⟩
  · obtain ⟨⟨a, b⟩, hab, he⟩ := List.mem_map.mp hm
    cases he
    exact ⟨b, (h a b hab).2.2⟩

/-- `lookRel_map` at a table over the keys `L`, where each key of `L` is related to some key and
only keys of `L` are related to keys. -/
theorem tabRel_map {Rk Rw : Value → Value → Prop} (hk : KeepsD Rk) {L X : List Value}
    (hLp : ∀ a ∈ L, IsPrim a = true) (hLr : ∀ a' ∈ L, ∃ a, FoV a ∧ Rk a a')
    (hLm : ∀ a a', Rk a a' → a' ∈ L) {la lb : Value → Value} {es : List MapEntry} {d : Value}
    (h : ∀ a b, MapEntry.MapEntry a b ∈ es → FoV a ∧ Rk a (la a) ∧ Rw b (lb b)) (hd : Rw d (lb d)) :
    TabRel Rk Rw L X es d (es.map fun e => .MapEntry (la (entryKey e)) (lb (entryVal e))) (lb d) := by
  obtain ⟨-, h2, h3, h4⟩ := lookRel_map hk h hd
  rw [tabRel_iff hLp]
  refine ⟨fun a' ha => ?_, fun a ha hn => ?_, fun a' ha => ?_, ⟨d, hd⟩, h4⟩
  · obtain ⟨a, fa, ra⟩ := hLr a' ha
    by_cases h0 : ∃ b ∈ entryKeys es, canonD b = canonD a
    · obtain ⟨b, hb, e⟩ := h0
      obtain ⟨w, hm⟩ := entryKeys_mem hb
      obtain ⟨fb, rb, -⟩ := h b w hm
      have e' : canonD (la b) = canonD a' := (hk _ _ _ _ fb fa rb ra).mp e
      have hm' : MapEntry.MapEntry (la b) (lb w) ∈
          es.map fun e => MapEntry.MapEntry (la (entryKey e)) (lb (entryVal e)) :=
        List.mem_map.mpr ⟨_, hm, rfl⟩
      obtain ⟨a0, f0, r0, rw0⟩ := h3 (la b) (mem_entryKeys hm')
      have e0 : canonD a0 = canonD a := ((hk _ _ _ _ f0 fb r0 rb).mpr rfl).trans e
      rw [mget_congr e0, mget_congr e'] at rw0
      exact ⟨a, fa, ra, rw0⟩
    · refine ⟨a, fa, ra, ?_⟩
      have h0' : ¬∃ b ∈ entryKeys (es.map fun e => MapEntry.MapEntry (la (entryKey e))
          (lb (entryVal e))), canonD b = canonD a' := by
        rintro ⟨b', hb', e'⟩
        obtain ⟨w', hm'⟩ := entryKeys_mem hb'
        obtain ⟨⟨b, w⟩, hm, he⟩ := List.mem_map.mp hm'
        simp only [MapEntry.MapEntry.injEq] at he
        obtain ⟨rfl, -⟩ := he
        obtain ⟨fb, rb, -⟩ := h b w hm
        exact h0 ⟨b, mem_entryKeys hm, (hk _ _ _ _ fb fa rb ra).mpr e'⟩
      rw [mget_none h0, mget_none h0']; exact hd
  · obtain ⟨a', ra, r⟩ := h2 a ha hn
    exact ⟨a', hLm _ _ ra, ra, r⟩
  · obtain ⟨a, -, ra, -⟩ := h3 a' ha
    exact .inl (hLm _ _ ra)

/-- A set of primitive values is lowered to itself. -/
theorem any_set_prims {K : CMap} {C : Codes} {CT : DCodes} {b : Ty} {xs : List Value}
    (h : ∀ x ∈ xs, IsPrim x = true) : VK K C .any (.SetV b xs) (.SetV b xs) CT :=
  vk_any.mpr (.kind (k := .mset none .prim) rfl rfl
    ⟨fun x hx => ⟨x, hx, h x hx, rfl⟩, fun x hx => ⟨x, hx, h x hx, rfl⟩⟩)

/-- A map between primitive values is lowered to itself. -/
theorem any_map_prims {K : CMap} {C : Codes} {CT : DCodes} {kt vt : Ty} {es : List MapEntry}
    {d : Value} (h : ∀ a b, MapEntry.MapEntry a b ∈ es → IsPrim a = true ∧ IsPrim b = true)
    (hd : IsPrim d = true) : VK K C .any (.MapV kt vt es d) (.MapV kt vt es d) CT := by
  have hk : KeepsD fun a b => VK K C .prim a b CT := fun a b a' b' _ _ h1 h2 => by
    rw [vk_primLike_eq rfl h1, vk_primLike_eq rfl h2]
  have := lookRel_map (Rw := fun a b => VK K C .prim a b CT) (la := id) (lb := id) hk (es := es)
    (d := d) (fun a b hab => ⟨.prim (h a b hab).1, ⟨(h a b hab).1, rfl⟩, ⟨(h a b hab).2, rfl⟩⟩)
    ⟨hd, rfl⟩
  have he : es.map (fun e => MapEntry.MapEntry (id (entryKey e)) (id (entryVal e))) = es := by
    conv_rhs => rw [← List.map_id es]
    exact List.map_congr_left fun e _ => by cases e; rfl
  rw [he] at this
  have hr : ∀ {es : List MapEntry},
      (∀ a b, MapEntry.MapEntry a b ∈ es → IsPrim a = true ∧ IsPrim b = true) → RepVE C.rep es es := by
    intro es
    induction es with
    | nil => exact fun _ => .nil
    | cons e es ih =>
      obtain ⟨a, b⟩ := e
      exact fun h => .cons (.leaf (isLeaf_prim (h a b (.head _)).1))
        (.leaf (isLeaf_prim (h a b (.head _)).2)) (ih fun a b hm => h a b (.tail _ hm))
  exact vk_any.mpr (.kind (k := .mmap none none .prim .prim) rfl rfl
    ⟨_, .map (hr h) (.leaf (isLeaf_prim hd)), K.keyTag_none _, this⟩)

section Elems
variable [Inox.Bridge.FunTyping] {K : CMap} {Cd : Vals} {C : Codes} {CT : DCodes}
  {cs : List Constructor} {ss : List ADTSort} {τ τs : List (Id × Id)} {ds : Insts}
  {M : List (Ty × Id)} {cd : Ty → Value → Int} {D : List Data}

/-- The values of the datatypes that have a kind, and their normal forms, are of their kinds and are
related by them to what they are lowered to: what the elements of a set or a map need. -/
def DataHas (cd : Ty → Value → Int) (Cd : Vals) (K : CMap) (C : Codes) (CT : DCodes)
    (cs : List Constructor) (ss : List ADTSort) (τ τs : List (Id × Id)) (M : List (Ty × Id))
    (ds : Insts) : Prop :=
  ∀ s Us e, ekOf τ ds (.ADTType s Us) = some e →
    (∀ x, OfTy cs ss (.ADTType s Us) x → Has K.kinds { Cd with coll := fun _ => True } e x) ∧
    ∀ y, Rep cs ss (.ADTType s Us) y → VK K C e y (lowC cs ss cd K τ τs M (.ADTType s Us) y) CT

/-- The datatypes that have a kind are of some datatypes whose fields are of first-order kinds. -/
def DataFo (τ : List (Id × Id)) (ds : Insts) (T : Id → List Ty → Option (Id × List LK)) : Prop :=
  ∃ E : Id → Bool, (∀ s Us e, ekOf τ ds (.ADTType s Us) = some e → foK E e = true) ∧ FoCtors E T

/-- The values of the datatypes that have a kind are lowered to values of the types that `lowTy`
gives. -/
def DataHasV (cd : Ty → Value → Int) (K : CMap) (cs : List Constructor) (ss : List ADTSort)
    (D : List Data) (τ τs : List (Id × Id)) (M : List (Ty × Id)) (ds : Insts) : Prop :=
  ∀ s Us e, ekOf τ ds (.ADTType s Us) = some e → ∀ y, Rep cs ss (.ADTType s Us) y →
    HasV D (lowC cs ss cd K τ τs M (.ADTType s Us) y) (lowTy τs M (.ADTType s Us))

mutual
/-- The kinds of `ekOf` are first-order, where the datatypes of `ds` are of `E`. -/
theorem ekOf_foK {E : Id → Bool} (hdE : ∀ s Us e, ekOf τ ds (.ADTType s Us) = some e → foK E e = true) : ∀ {A : Ty} {e : LK}, ekOf τ ds A = some e → foK E e = true
  | .IntegerType, _, h | .BooleanType, _, h | .RealType, _, h | .StringType, _, h
  | .CharType, _, h | .UnitType, _, h | .RoundingModeType, _, h => by cases h; rfl
  | .BVType s w, _, h => by
    simp only [ekOf] at h
    split at h <;> cases h
    cases s <;> rfl
  | .FPType _ _, _, h => by
    simp only [ekOf] at h
    split at h <;> cases h
    rfl
  | .TypeParameter _, _, h => by
    obtain ⟨c, -, rfl⟩ := Option.map_eq_some_iff.mp h; rfl
  | .ADTType s Us, _, h => hdE s Us _ h
  | .RefinementType _ T _, _, h => ekOf_foK hdE (A := T) h
  | .TupleType Ts, _, h => by
    obtain ⟨ks, hk, rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [foK]; exact ekOfs_foK hdE hk
  | .SigmaType ps U, _, h => by
    rw [ekOf_sigma] at h
    obtain ⟨ks, hk, rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [foK]; exact ekOfs_foK hdE hk
  | .SetType A, _, h => by
    obtain ⟨k, hk, rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [foK]; exact ekOf_foK hdE (A := A) hk
  | .MapType A B, _, h => by
    simp only [ekOf] at h
    split at h <;> cases h
    next hk hw hc => simp only [foK, ekOf_foK hdE hk, ekOf_foK hdE hw, Option.any_some, hc, Bool.and_self]
  | .BagType _, _, h | .FunctionType _ _, _, h | .PropType, _, h
  | .PiType _ _, _, h => by simp [ekOf] at h
termination_by A => 2 * sizeOf A
decreasing_by all_goals sigma_dec
theorem ekOfs_foK {E : Id → Bool} (hdE : ∀ s Us e, ekOf τ ds (.ADTType s Us) = some e → foK E e = true) : ∀ {As : List Ty} {es : List LK}, ekOfs τ ds As = some es → foKs E es = true
  | [], _, h => by cases h; rfl
  | A :: As, _, h => by
    simp only [ekOfs] at h
    split at h <;> cases h
    next hk hks => simp only [foKs, ekOf_foK hdE hk, ekOfs_foK hdE hks, Bool.and_self]
termination_by As => 2 * sizeOf As - 1
decreasing_by all_goals sigma_dec
end

mutual
/-- The values of a type are of the kind of the type, whatever `Cd.coll` asks. -/
theorem ek_hasT (hD : DataHas cd Cd K C CT cs ss τ τs M ds) :
    ∀ {A : Ty} {e : LK}, ekOf τ ds A = some e →
    ∀ {x : Value}, OfTy cs ss A x → Has K.kinds { Cd with coll := fun _ => True } e x
  | .IntegerType, _, h, _, hx => by cases h; cases hx; exact .int _
  | .BooleanType, _, h, _, hx => by cases h; cases hx; exact .bool _
  | .RealType, _, h, _, hx => by
    cases h
    cases hx with | real h => obtain ⟨q, rfl, rfl⟩ := h; exact .real (rat_canon q)
  | .StringType, _, h, _, hx => by cases h; cases hx with | str h => exact .str h
  | .CharType, _, h, _, hx => by cases h; cases hx with | char h => exact .char h
  | .UnitType, _, h, _, hx => by cases h; cases hx; exact .unit
  | .RoundingModeType, _, h, _, hx => by cases h; cases hx; exact .rm _
  | .BVType s w, _, h, _, hx => by
    simp only [ekOf] at h
    split at h <;> cases h
    cases hx with | bv h => cases s <;> first | exact .bv h | exact .sbv h
  | .FPType _ _, _, h, _, hx => by
    simp only [ekOf] at h
    split at h <;> cases h
    cases hx with | fp h hc => exact .fp h hc
  | .TypeParameter _, _, h, _, hx => by
    obtain ⟨c, -, rfl⟩ := Option.map_eq_some_iff.mp h
    cases hx; exact .wrap _
  | .ADTType s Us, _, h, _, hx => (hD s Us _ h).1 _ hx
  | .RefinementType _ T _, _, h, _, hx => by
    cases hx with | refine hx => exact ek_hasT hD (A := T) h hx
  | .TupleType Ts, _, h, _, hx => by
    obtain ⟨ks, hk, rfl⟩ := Option.map_eq_some_iff.mp h
    cases hx with | tuple hx => exact eks_hasT hD hk hx
  | .SigmaType ps U, _, h, _, hx => by
    rw [ekOf_sigma] at h
    obtain ⟨ks, hk, rfl⟩ := Option.map_eq_some_iff.mp h
    replace hx := ofTy_sigma_tuple.mp hx
    cases hx with | tuple hx => exact eks_hasT hD hk hx
  | .SetType A, _, h, _, hx => by
    obtain ⟨k, hk, rfl⟩ := Option.map_eq_some_iff.mp h
    cases hx with
    | set hx hA hn =>
      exact .mset (fun x hm => ek_hasT hD hk (hx x hm)) (fun T hT => by cases hT; exact hA)
        (prims_distinct_ofTy hx hn) trivial
  | .MapType A B, _, h, _, hx => by
    simp only [ekOf] at h
    split at h <;> cases h
    next hk hw hc =>
    cases hx with
    | map h1 h2 hd hA hB hn =>
      exact .mmap (fun a b hm => ek_hasT hD hk (h1 a b hm)) (fun a b hm => ek_hasT hD hw (h2 a b hm))
        (ek_hasT hD hw hd) (fun T hT => by cases hT; exact hA) (fun T hT => by cases hT; exact hB)
        (prims_distinct_ofTy (fun x hm => by
          obtain ⟨w, hw⟩ := entryKeys_mem hm; exact h1 x w hw) hn)
        trivial
  | .BagType _, _, h, _, _ | .FunctionType _ _, _, h, _, _
  | .PropType, _, h, _, _ | .PiType _ _, _, h, _, _ => by
    simp [ekOf] at h
termination_by A => 2 * sizeOf A
decreasing_by all_goals sigma_dec
theorem eks_hasT (hD : DataHas cd Cd K C CT cs ss τ τs M ds) :
    ∀ {As : List Ty} {es : List LK},
    ekOfs τ ds As = some es → ∀ {xs : List Value}, OfTys cs ss (As.map (Param.Param "")) xs →
      Has K.kinds { Cd with coll := fun _ => True } (.tuple es) (.TupleV xs)
  | [], _, h, _, hx => by cases h; cases hx; exact .tupleNil
  | A :: As, _, h, _, hx => by
    simp only [ekOfs] at h
    split at h <;> cases h
    next hk hks =>
    cases hx with | cons hx hxs => exact .tupleCons (ek_hasT hD hk hx) (eks_hasT hD hks hxs)
termination_by As => 2 * sizeOf As - 1
decreasing_by all_goals sigma_dec
end

/-- The values of a type are of the kind of the type, where `Cd.coll` holds of their sets and
maps. -/
theorem ek_has (hD : DataHas cd Cd K C CT cs ss τ τs M ds) {A : Ty} {e : LK} (he : ekOf τ ds A = some e)
    {x : Value} (hx : OfTy cs ss A x) (hc : HasColls Cd.coll x) : Has K.kinds Cd e x :=
  has_of_colls (Cd := { Cd with coll := fun _ => True }) (Cd' := Cd) (fun _ _ h => h) (fun _ h => h)
    (ek_hasT hD he hx) hc

/-- The values of a type that has a kind, and their normal forms, are first-order. -/
theorem ek_foV (hD : DataHas cd Cd K C CT cs ss τ τs M ds) (hE : DataFo τ ds K.kinds) {A : Ty} {e : LK}
    (he : ekOf τ ds A = some e) {y : Value} (hy : Rep cs ss A y) : FoV y := by
  obtain ⟨x, hx, hy⟩ := hy
  obtain ⟨E, hdE, hE⟩ := hE
  have := has_foV hE (ek_hasT hD he hx) (ekOf_foK hdE he)
  rcases hy with rfl | rfl
  · exact this
  · exact foV_canonD this

/-! ### The lowered types of keys -/

section
variable {W : Id → Bool} (hW : ∀ a s, τs.lookup a = some s → W s = true)
include hW

mutual
/-- The lowered type of a type of keys that is `countless` is `countless` with the datatypes that wrap the
integers of type parameters. -/
theorem countlessW_lowTy : ∀ T : Ty, countless (erase T) = true → countlessW W (erase (lowTy τs M T)) = true
  | .IntegerType, _ | .RealType, _ | .StringType, _ => rfl
  | .TypeParameter a, _ => by
    simp only [lowTy]
    split
    · next s hs => simpa only [erase, erase_all, countlessW] using hW a s hs
    · rfl
  | .TupleType Ts, h => by
    simp only [erase, countless] at h
    simp only [lowTy, erase, countlessW]; exact countlessAnyW_lowTys Ts h
  | .SetType T, h => by
    simp only [erase, countless] at h
    simp only [lowTy, erase, countlessW]; exact countlessW_lowTy T h
  | .RefinementType _ T _, h => by
    simp only [erase] at h
    simp only [lowTy]; exact countlessW_lowTy T h
  | .MapType A B, h => by
    simp only [erase, countless, Bool.or_eq_true] at h
    simp only [lowTy, erase, countlessW, Bool.or_eq_true]
    exact h.imp (countlessW_lowTy A) (countlessW_lowTy B)
  | .SigmaType ps U, h => by
    rw [lowTy_sigma]
    have e : erase (.SigmaType ps U) = erase (.TupleType (param_types ps ++ [U])) := erase_sigma ps U
    rw [e] at h
    simp only [erase, countless] at h
    simp only [lowTy, erase, countlessW]; exact countlessAnyW_lowTys _ h
  | .BooleanType, h | .UnitType, h | .CharType, h | .BVType _ _, h | .FPType _ _, h
  | .RoundingModeType, h | .BagType _, h | .FunctionType _ _, h | .ADTType _ _, h
  | .PropType, h | .PiType _ _, h => by simp [erase, countless] at h
termination_by T => 2 * sizeOf T
decreasing_by all_goals sigma_dec

/-- `countlessW_lowTy` of some type of a list. -/
theorem countlessAnyW_lowTys : ∀ Ts : List Ty, countlessAny (erase_all Ts) = true →
    countlessAnyW W (erase_all (lowTys τs M Ts)) = true
  | [], h => by simp [erase_all, countlessAny] at h
  | T :: Ts, h => by
    simp only [erase_all, countlessAny, Bool.or_eq_true] at h
    simp only [lowTys, erase_all, countlessAnyW, Bool.or_eq_true]
    exact h.imp (countlessW_lowTy T) (countlessAnyW_lowTys Ts)
termination_by Ts => 2 * sizeOf Ts - 1
decreasing_by all_goals sigma_dec
end
end

/-- The lowering of types of keys (`lowTy`) gives keys that `K` lowers the stored ones to (`CMap.KeyTag`). -/
class LowKeys (K : CMap) (τs : List (Id × Id)) (M : List (Ty × Id)) : Prop where
  low : ∀ T A', countless (erase T) = true → erase A' = erase (lowTy τs M T) → K.keyTy (erase T) A'

instance lowKeys_link {R : InputRead} {L : Link} {M : List (Ty × Id)} : LowKeys (L.sig R).cmap L.τs M where
  low T A' h e _ := e ▸ countlessW_lowTy (fun a s hs => by
    simp only [Link.sig, List.any_eq_true, beq_iff_eq]
    obtain ⟨l1, l2, e, -⟩ := List.lookup_eq_some_iff.mp hs
    exact ⟨(a, s), by simp [e], rfl⟩) T h

/-- The lowered map of keys of the type `A` has keys of the type that `K` lowers the stored ones to. -/
theorem LowKeys.keyTag_erase [LowKeys K τs M] {A A' : Ty} (h : erase A' = erase (lowTy τs M A)) :
    K.KeyTag (some (erase A)) A' := fun T hT => by
  cases hT
  cases hc : countless (erase A)
  · exact K.fin_keyTy _ _ hc
  · exact LowKeys.low A A' hc h

theorem LowKeys.keyTag [LowKeys K τs M] (A : Ty) : K.KeyTag (some (erase A)) (lowTy τs M A) :=
  LowKeys.keyTag_erase rfl

mutual
/-- The values of a type that has a kind, and their normal forms, are related by the kind to what
they are lowered to. -/
theorem ek_vk [LowKeys K τs M] (hr : C.Plain) (hD : DataHas cd Cd K C CT cs ss τ τs M ds) (hE : DataFo τ ds K.kinds)
    (hK : ∀ c tps d tps' c', K c tps = some c' → K d tps' = some c' → c = d) :
    ∀ {A : Ty} {e : LK}, ekOf τ ds A = some e → ∀ {y : Value}, Rep cs ss A y →
      VK K C e y (lowC cs ss cd K τ τs M A y) CT
  | .IntegerType, _, h, _, hy => by
    cases h; cases rep_prim hy (fun x h => by cases h; rfl)
    exact ⟨⟨_, rfl⟩, by simp [lowC, lowerIn, wrapTy, lowerT, lowerV]⟩
  | .BooleanType, _, h, _, hy => by
    cases h; cases rep_prim hy (fun x h => by cases h; rfl)
    exact ⟨⟨_, rfl⟩, by simp [lowC, lowerIn, wrapTy, lowerT, lowerV]⟩
  | .RealType, _, h, _, hy => by
    cases h
    cases rep_prim hy (fun x h => by cases h; rfl) with
    | real h =>
      obtain ⟨q, rfl, rfl⟩ := h
      exact ⟨⟨_, _, rfl, rat_canon q⟩, by simp [lowC, lowerIn, wrapTy, lowerT, lowerV]⟩
  | .StringType, _, h, _, hy => by
    cases h
    cases rep_prim hy (fun x h => by cases h; rfl) with
    | str h => exact ⟨⟨_, rfl, h⟩, by simp [lowC, lowerIn, wrapTy, lowerT, lowerV]⟩
  | .CharType, _, h, _, hy => by
    cases h
    cases rep_prim hy (fun x h => by cases h; rfl) with
    | char h => exact ⟨_, rfl, by simp [lowC, lowerIn, wrapTy, lowerT, lowerV], by decide, h.1, h.2⟩
  | .UnitType, _, h, _, hy => by
    cases h; cases rep_prim hy (fun x h => by cases h; rfl)
    exact ⟨rfl, by simp [lowC, lowerIn, wrapTy, lowerT, lowerV]⟩
  | .RoundingModeType, _, h, _, hy => by
    cases h; cases rep_prim hy (fun x h => by cases h; rfl)
    exact ⟨_, rfl, by simp [lowC, lowerIn, wrapTy, lowerT, lowerV]⟩
  | .BVType s w, _, h, _, hy => by
    simp only [ekOf] at h
    split at h <;> cases h
    cases rep_prim hy (fun x h => by cases h; rfl) with
    | bv h =>
      cases s
      · exact ⟨⟨_, rfl, h⟩, by simp [lowC, lowerIn, wrapTy, lowerT, lowerV]⟩
      · exact ⟨_, rfl, by simp [lowC, lowerIn, wrapTy, lowerT, lowerV], h⟩
  | .FPType _ _, _, h, _, hy => by
    simp only [ekOf] at h
    split at h <;> cases h
    cases rep_prim hy (fun x h => by cases h; rfl) with
    | fp h hc => exact ⟨_, rfl, by simp [lowC, lowerIn, wrapTy, lowerT, lowerV], h, hc⟩
  | .TypeParameter _, _, h, _, hy => by
    obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.mp h
    cases rep_prim hy (fun x h => by cases h; rfl)
    exact ⟨_, [], rfl, by simp [lowC, lowerIn, wrapTy, hc]⟩
  | .ADTType s Us, _, h, _, hy => (hD s Us _ h).2 _ hy
  | .RefinementType _ T _, _, h, _, hy => by
    simp only [lowC]
    exact ek_vk hr hD hE hK (A := T) h (rep_refine hy)
  | .TupleType Ts, _, h, _, hy => by
    obtain ⟨ks, hk, rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨ys, rfl, hys⟩ := rep_tuple hy
    simp only [lowC, VK]
    exact eks_vk hr hD hE hK hk hys
  | .SigmaType ps U, _, h, _, hy => by
    rw [ekOf_sigma] at h
    obtain ⟨ks, hk, rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨ys, rfl, hys⟩ := rep_sigma hy
    rw [lowC_sigma]
    simp only [lowC, VK]
    exact eks_vk hr hD hE hK hk hys
  | .SetType A, _, h, _, hy => by
    obtain ⟨k, hk, rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨A', ys, rfl, hys⟩ := rep_set hy
    simp only [lowC, VK]
    refine ⟨fun x hx => ⟨_, List.mem_map_of_mem hx, ek_vk hr hD hE hK hk (hys x hx)⟩, fun z hz => ?_⟩
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hz
    exact ⟨x, hx, ek_vk hr hD hE hK hk (hys x hx)⟩
  | .MapType A B, _, h, _, hy => by
    simp only [ekOf] at h
    split at h <;> cases h
    next hk hw hc =>
    obtain ⟨A', B', es, d, rfl, hd, hes⟩ := rep_map hy
    refine (vk_own hr).mpr ?_
    simp only [lowC, Own.VK]
    refine ⟨LowKeys.keyTag A, (mapLooks_none (tabAt_countless (by simpa using hc) _)).mpr ?_⟩
    exact lookRel_map (let ⟨_, hdE, hE'⟩ := hE; Own.vk_keepsD hK hE' (ekOf_foK hdE hk))
      (fun a b hm => ⟨ek_foV hD hE hk (hes a b hm).1,
        (vk_own hr).mp (ek_vk hr hD hE hK hk (hes a b hm).1),
        (vk_own hr).mp (ek_vk hr hD hE hK hw (hes a b hm).2)⟩)
      ((vk_own hr).mp (ek_vk hr hD hE hK hw hd))
  | .BagType _, _, h, _, _ | .FunctionType _ _, _, h, _, _
  | .PropType, _, h, _, _ | .PiType _ _, _, h, _, _ => by
    simp [ekOf] at h
termination_by A => 2 * sizeOf A
decreasing_by all_goals sigma_dec
theorem eks_vk [LowKeys K τs M] (hr : C.Plain) (hD : DataHas cd Cd K C CT cs ss τ τs M ds) (hE : DataFo τ ds K.kinds)
    (hK : ∀ c tps d tps' c', K c tps = some c' → K d tps' = some c' → c = d) :
    ∀ {As : List Ty} {es : List LK}, ekOfs τ ds As = some es → ∀ {ys : List Value},
      List.Forall₂ (Rep cs ss) As ys → VKs K C es ys (lowCs cs ss cd K τ τs M As ys) CT
  | [], _, h, _, .nil => by cases h; simp only [lowCs, lowerVs, VKs]
  | A :: As, _, h, _, .cons hy hys => by
    simp only [ekOfs] at h
    split at h <;> cases h
    next hk hks =>
    simp only [lowCs, VKs]
    exact ⟨ek_vk hr hD hE hK hk hy, eks_vk hr hD hE hK hks hys⟩
termination_by As => 2 * sizeOf As - 1
decreasing_by all_goals sigma_dec
end

/-- The normal form of a value of a type that has a kind is lowered to what the kind relates the
value to. -/
theorem ek_vk_canon [LowKeys K τs M] (hr : C.Plain) (hD : DataHas cd Cd K C CT cs ss τ τs M ds) (hE : DataFo τ ds K.kinds)
    (hK : ∀ c tps d tps' c', K c tps = some c' → K d tps' = some c' → c = d) {A : Ty} {e : LK}
    (he : ekOf τ ds A = some e) {x : Value} (hx : OfTy cs ss A x) :
    VK K C e x (lowC cs ss cd K τ τs M A (canonD x)) CT :=
  vk_leftD hr e _ _ _ (ek_vk hr hD hE hK he (rep_canon hx)) (canonD_idem x)

/-! ## The types that values are lowered to -/

mutual
/-- The types that elements are lowered to are of those that the semantics compares. -/
theorem ek_eqTy (hF : FoData D) : ∀ {A : Ty}, ekTyOk D τ τs M A = true →
    Fo (lowTy τs M A) ∧ FoIn (foNames D) (lowTy τs M A)
  | .IntegerType, _ | .BooleanType, _ | .RealType, _ | .StringType, _ | .CharType, _
  | .UnitType, _ | .RoundingModeType, _ | .BVType _ _, _ | .FPType _ _, _
  | .FunctionType _ _, _ | .PiType _ _, _ => ⟨trivial, trivial⟩
  | .TypeParameter _, h => by
    simp only [ekTyOk] at h
    split at h
    · next c s hc hs =>
      simp only [Bool.and_eq_true, List.contains_iff_mem] at h
      simp only [lowTy, hs]
      exact ⟨trivial, h.2⟩
    · cases h
  | .ADTType _ _, h => by
    simp only [ekTyOk, Bool.and_eq_true, List.contains_iff_mem] at h
    exact ⟨trivial, h.2⟩
  | .RefinementType _ T _, h => ek_eqTy hF (A := T) h
  | .TupleType Ts, h => by
    simp only [ekTyOk, Bool.and_eq_true] at h
    exact ek_eqTys hF h.1
  | .SigmaType ps U, h => by
    rw [ekTyOk_sigma] at h
    rw [lowTy_sigma]
    simp only [ekTyOk, Bool.and_eq_true] at h
    exact ek_eqTys hF h.1
  | .SetType A, h => by
    simp only [ekTyOk, Bool.and_eq_true] at h
    exact ek_eqTy hF (A := A) h.1
  | .MapType A B, h => by
    simp only [ekTyOk, Bool.and_eq_true] at h
    have h1 := ek_eqTy hF h.1.1
    have h2 := ek_eqTy hF h.1.2
    exact ⟨⟨h1.1, h2.1⟩, ⟨h1.2, h2.2⟩⟩
  | .BagType _, h
  | .PropType, h => by simp [ekTyOk] at h
termination_by A => 2 * sizeOf A
decreasing_by all_goals sigma_dec
theorem ek_eqTys (hF : FoData D) : ∀ {As : List Ty}, ekTysOk D τ τs M As = true →
    Fos (lowTys τs M As) ∧ FoIns (foNames D) (lowTys τs M As)
  | [], _ => ⟨trivial, trivial⟩
  | A :: As, h => by
    simp only [ekTysOk, Bool.and_eq_true] at h
    have h1 := ek_eqTy hF h.1
    have h2 := ek_eqTys hF h.2
    exact ⟨⟨h1.1, h2.1⟩, ⟨h1.2, h2.2⟩⟩
termination_by As => 2 * sizeOf As - 1
decreasing_by all_goals sigma_dec
end

theorem ek_eq (hF : FoData D) {A : Ty} (h : ekTyOk D τ τs M A = true) : EqTy D (lowTy τs M A) :=
  ⟨(ek_eqTy hF h).1, .inr ⟨hF, (ek_eqTy hF h).2⟩⟩

mutual
/-- The types that elements are lowered to are of the bridge. -/
theorem ek_frag (hF : FoData D) : ∀ {A : Ty}, ekTyOk D τ τs M A = true → FragTy D (lowTy τs M A)
  | .IntegerType, _ | .BooleanType, _ | .RealType, _ | .StringType, _
  | .FunctionType _ _, _ | .PiType _ _, _ => trivial
  | .CharType, _ => by simp [lowTy, FragTy]
  | .RoundingModeType, _ => by simp [lowTy, FragTy]
  | .UnitType, h => ⟨trivial, h⟩
  | .BVType _ _, h => by simpa [ekTyOk, lowTy, FragTy] using h
  | .FPType _ _, h => by simpa [ekTyOk, lowTy, FragTy] using h
  | .TypeParameter _, h => by
    simp only [ekTyOk] at h
    split at h
    · next c s hc hs =>
      simp only [Bool.and_eq_true] at h
      simp only [lowTy, hs, FragTy]
      exact h.1.2
    · cases h
  | .ADTType _ _, h => by
    simp only [ekTyOk, Bool.and_eq_true] at h
    exact h.1
  | .RefinementType _ T _, h => ek_frag hF (A := T) h
  | .TupleType Ts, h => by
    simp only [ekTyOk, Bool.and_eq_true] at h
    exact ⟨ek_frags hF h.1, h.2⟩
  | .SigmaType ps U, h => by
    rw [ekTyOk_sigma] at h
    rw [lowTy_sigma]
    simp only [ekTyOk, Bool.and_eq_true] at h
    exact ⟨ek_frags hF h.1, h.2⟩
  | .SetType A, h => by
    simp only [ekTyOk, Bool.and_eq_true] at h
    exact ⟨ek_frag hF (A := A) h.1, .inl (ek_eq hF h.1)⟩
  | .MapType A B, h => by
    simp only [ekTyOk, Bool.and_eq_true] at h
    exact ⟨ek_frag hF h.1.1, ek_frag hF h.1.2, Or.inl h.2.1, ek_eq hF h.1.1, ek_eq hF h.1.2, h.2.2⟩
  | .BagType _, h
  | .PropType, h => by simp [ekTyOk] at h
termination_by A => 2 * sizeOf A
decreasing_by all_goals sigma_dec
theorem ek_frags (hF : FoData D) : ∀ {As : List Ty}, ekTysOk D τ τs M As = true →
    FragTys D (lowTys τs M As)
  | [], _ => trivial
  | A :: As, h => by
    simp only [ekTysOk, Bool.and_eq_true] at h
    exact ⟨ek_frag hF h.1, ek_frags hF h.2⟩
termination_by As => 2 * sizeOf As - 1
decreasing_by all_goals sigma_dec
end

mutual
/-- The values of a type that has a kind, and their normal forms, are lowered to values of the type
that `lowTy` gives. -/
theorem ek_hasV (hF : FoData D) (hD : DataHasV cd K cs ss D τ τs M ds) :
    ∀ {A : Ty} {e : LK}, ekOf τ ds A = some e → ekTyOk D τ τs M A = true → ∀ {y : Value},
      Rep cs ss A y → HasV D (lowC cs ss cd K τ τs M A y) (lowTy τs M A)
  | .IntegerType, _, _, _, _, hy | .BooleanType, _, _, _, _, hy => by
    cases rep_prim hy (fun x h => by cases h; rfl)
    simp [lowC, lowerIn, wrapTy, lowerT, lowerV, HasV, lowTy]
  | .RealType, _, _, _, _, hy => by
    cases rep_prim hy (fun x h => by cases h; rfl) with
    | real h => simpa [lowC, lowerIn, wrapTy, lowerT, lowerV, HasV, lowTy] using h
  | .StringType, _, _, _, _, hy => by
    cases rep_prim hy (fun x h => by cases h; rfl) with
    | str h => simpa [lowC, lowerIn, wrapTy, lowerT, lowerV, HasV, lowTy] using h
  | .CharType, _, _, _, _, hy => by
    cases rep_prim hy (fun x h => by cases h; rfl) with
    | char h =>
      simp only [lowC, lowerIn, wrapTy, lowerT, lowerV, HasV, lowTy]
      exact ⟨trivial, trivial, by decide, h⟩
  | .UnitType, _, _, h, _, hy => by
    cases rep_prim hy (fun x h => by cases h; rfl)
    simp only [lowC, lowerIn, wrapTy, lowerT, lowerV, HasV, lowTy]
    exact ⟨⟨trivial, h⟩, trivial⟩
  | .RoundingModeType, _, _, _, _, hy => by
    cases rep_prim hy (fun x h => by cases h; rfl) with
    | rm m =>
      simp only [lowC, lowerIn, wrapTy, lowerT, lowerV, HasV, lowTy]
      exact ⟨trivial, trivial, by decide, by cases m <;> decide, by cases m <;> decide⟩
  | .BVType _ _, _, _, _, _, hy => by
    cases rep_prim hy (fun x h => by cases h; rfl) with
    | bv h => simpa [lowC, lowerIn, wrapTy, lowerT, lowerV, HasV, lowTy] using h
  | .FPType _ _, _, _, hok, _, hy => by
    cases rep_prim hy (fun x h => by cases h; rfl) with
    | fp h hc hf =>
      simp only [ekTyOk, decide_eq_true_eq] at hok
      simp only [lowC, lowerIn, wrapTy, lowerT, lowerV, HasV, lowTy]
      exact ⟨trivial, trivial, hok, h⟩
  | .TypeParameter _, _, _, hok, _, hy => by
    simp only [ekTyOk] at hok
    split at hok
    · next c s hc hs =>
      simp only [Bool.and_eq_true] at hok
      cases rep_prim hy (fun x h => by cases h; rfl) with
      | tparam _ i =>
        simp only [lowC, lowerIn, wrapTy, hc, lowTy, hs]
        exact wrapOk_hasV hok.1.1 i
    · cases hok
  | .ADTType s Us, _, h, _, _, hy => hD s Us _ h _ hy
  | .RefinementType _ T _, _, h, hok, _, hy => by
    simp only [lowC, lowTy]
    exact ek_hasV hF hD (A := T) h hok (rep_refine hy)
  | .TupleType Ts, _, h, hok, _, hy => by
    obtain ⟨ks, hk, rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨ys, rfl, hys⟩ := rep_tuple hy
    have hfr := ek_frag hF hok
    simp only [ekTyOk, Bool.and_eq_true] at hok
    simp only [lowTy] at hfr
    simp only [lowC, lowTy, HasV]
    exact ⟨hfr, ek_hasVs hF hD hk hok.1 hys⟩
  | .SigmaType ps U, _, h, hok, _, hy => by
    rw [ekOf_sigma] at h
    obtain ⟨ks, hk, rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨ys, rfl, hys⟩ := rep_sigma hy
    rw [lowC_sigma, lowTy_sigma]
    rw [ekTyOk_sigma] at hok
    have hfr := ek_frag hF hok
    simp only [ekTyOk, Bool.and_eq_true] at hok
    simp only [lowTy] at hfr
    simp only [lowC, lowTy, HasV]
    exact ⟨hfr, ek_hasVs hF hD hk hok.1 hys⟩
  | .SetType A, _, h, hok, _, hy => by
    obtain ⟨k, hk, rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨A', ys, rfl, hys⟩ := rep_set hy
    have hok : ekTyOk D τ τs M A = true := by simp only [ekTyOk, Bool.and_eq_true] at hok; exact hok.1
    simp only [lowC, lowTy, HasV]
    refine ⟨erase_frag (ek_frag hF hok), ⟨ek_frag hF hok, .inl (ek_eq hF hok)⟩,
      hasVall_iff.mpr fun z hz => ?_⟩
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hz
    exact ek_hasV hF hD hk hok (hys x hx)
  | .MapType A B, _, h, hok, _, hy => by
    simp only [ekOf] at h
    split at h <;> cases h
    next hk hw hc =>
    obtain ⟨A', B', es, d, rfl, hd, hes⟩ := rep_map hy
    simp only [ekTyOk, Bool.and_eq_true] at hok
    obtain ⟨⟨hA, hB⟩, hi, hff⟩ := hok
    simp only [lowC, lowTy, HasV]
    refine ⟨erase_frag (ek_frag hF hA), erase_frag (ek_frag hF hB), ek_frag hF hA, ek_frag hF hB,
      ⟨Or.inl hi, ek_eq hF hA, ek_eq hF hB, hff⟩, ek_hasV hF hD hw hB hd,
      hasEs_iff.mpr fun en hen => ?_⟩
    obtain ⟨⟨a, b⟩, hab, rfl⟩ := List.mem_map.mp hen
    exact ⟨ek_hasV hF hD hk hA (hes a b hab).1, ek_hasV hF hD hw hB (hes a b hab).2⟩
  | .BagType _, _, h, _, _, _
  | .FunctionType _ _, _, h, _, _, _ | .PropType, _, h, _, _, _ | .PiType _ _, _, h, _, _, _ => by
    simp [ekOf] at h
termination_by A => 2 * sizeOf A
decreasing_by all_goals sigma_dec
theorem ek_hasVs (hF : FoData D) (hD : DataHasV cd K cs ss D τ τs M ds) :
    ∀ {As : List Ty} {es : List LK}, ekOfs τ ds As = some es → ekTysOk D τ τs M As = true →
      ∀ {ys : List Value}, List.Forall₂ (Rep cs ss) As ys →
      HasVs D (lowCs cs ss cd K τ τs M As ys) (lowTys τs M As)
  | [], _, _, _, _, .nil => by simp only [lowCs, lowerVs, lowTys, HasVs]
  | A :: As, _, h, hok, _, .cons hy hys => by
    simp only [ekOfs] at h
    split at h <;> cases h
    next hk hks =>
    simp only [ekTysOk, Bool.and_eq_true] at hok
    simp only [lowCs, lowTys, HasVs]
    exact ⟨ek_hasV hF hD hk hok.1 hy, ek_hasVs hF hD hks hok.2 hys⟩
termination_by As => 2 * sizeOf As - 1
decreasing_by all_goals sigma_dec
end

/-! ## Maps over keys of a finite tag -/

theorem tabK_spec {A B : Ty} {e : LK} (h : tabK τ ds A B = some e) :
    ∃ k w, ekOf τ ds A = some k ∧ ekOf τ ds B = some w ∧ finTag (erase A) = true ∧
      e = .mmap (some (erase A)) (some (erase B)) k w := by
  unfold tabK at h
  split at h <;> cases h
  next hk hw hc => exact ⟨_, _, hk, hw, hc, rfl⟩

/-- A kind of keys of `ekOf` that has tables is that of the Booleans, of bit-vectors, of characters,
of rounding modes or of floating-point numbers, whose tables are over values of the lowered type: the values of the lowered type
are the keys of the tables and those that no key is lowered to (`LK.tabExtra`). -/
theorem ekOf_tabKeys : ∀ {A : Ty} {k : LK}, ekOf τ ds A = some k → k.isTab = true →
    finTag (lowTy τs M A) = true ∧ ∀ a, a ∈ tagKeys (lowTy τs M A) ↔ a ∈ k.tabKeys ∨ a ∈ k.tabExtra
  | .BooleanType, _, h, _ => by cases h; exact ⟨rfl, fun a => by simp [LK.tabKeys, LK.tabExtra, lowTy]⟩
  | .BVType s w, _, h, ht => by
    simp only [ekOf] at h
    split at h <;> cases h
    cases s <;> simp_all [LK.isTab, LK.tabKeys, LK.tabExtra, lowTy, finTag]
  | .RefinementType _ T _, _, h, ht => by
    simpa only [lowTy] using ekOf_tabKeys (A := T) h ht
  | .CharType, _, h, _ => by cases h; exact ⟨rfl, fun a => by simp [LK.tabKeys, LK.tabExtra, lowTy]⟩
  | .RoundingModeType, _, h, _ => by
    cases h
    have e : tagKeys (lowTy τs M .RoundingModeType) = LK.rm.tabKeys ++ LK.rm.tabExtra := rfl
    exact ⟨rfl, fun a => by rw [e, List.mem_append]⟩
  | .IntegerType, _, h, ht | .RealType, _, h, ht | .StringType, _, h, ht
  | .UnitType, _, h, ht => by cases h; simp [LK.isTab] at ht
  | .FPType e s, _, h, ht => by
    simp only [ekOf] at h
    split at h <;> cases h
    exact ⟨rfl, fun a => Inox.Lowered.mem_tagKeys_fp⟩
  | .TypeParameter _, _, h, ht => by
    obtain ⟨c, -, rfl⟩ := Option.map_eq_some_iff.mp h; simp [LK.isTab] at ht
  | .ADTType s Us, _, h, ht => by
    simp only [ekOf] at h
    split at h
    · cases h; simp [LK.isTab] at ht
    · split at h <;> cases h; simp [LK.isTab] at ht
  | .TupleType _, _, h, ht => by
    obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.mp h; simp [LK.isTab] at ht
  | .SigmaType ps U, _, h, ht => by
    rw [ekOf_sigma] at h
    obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.mp h; simp [LK.isTab] at ht
  | .SetType _, _, h, ht => by
    obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.mp h; simp [LK.isTab] at ht
  | .MapType A B, _, h, ht => by
    simp only [ekOf] at h
    split at h <;> cases h
    simp [LK.isTab] at ht
  | .BagType _, _, h, _ | .FunctionType _ _, _, h, _ | .PropType, _, h, _ | .PiType _ _, _, h, _ => by
    simp [ekOf] at h
termination_by A => 2 * sizeOf A

/-- The maps of a type of `tabK` are of its kind, whatever `Cd.coll` asks. -/
theorem tab_hasT (hD : DataHas cd Cd K C CT cs ss τ τs M ds) {A B : Ty} {e : LK}
    (h : tabK τ ds A B = some e) {x : Value} (hx : OfTy cs ss (.MapType A B) x) :
    Has K.kinds { Cd with coll := fun _ => True } e x := by
  obtain ⟨k, w, hk, hw, -, rfl⟩ := tabK_spec h
  cases hx with
  | map h1 h2 hd hA hB hn =>
    exact .mmap (fun a b hm => ek_hasT hD hk (h1 a b hm)) (fun a b hm => ek_hasT hD hw (h2 a b hm))
      (ek_hasT hD hw hd) (fun T hT => by cases hT; exact hA) (fun T hT => by cases hT; exact hB)
      (prims_distinct_ofTy (fun x hm => by
        obtain ⟨w, hw⟩ := entryKeys_mem hm; exact h1 x w hw) hn)
      trivial

/-- The maps of a type of `tabK` are of its kind, where `Cd.coll` holds of their sets and maps. -/
theorem tab_has (hD : DataHas cd Cd K C CT cs ss τ τs M ds) {A B : Ty} {e : LK}
    (h : tabK τ ds A B = some e) {x : Value} (hx : OfTy cs ss (.MapType A B) x)
    (hc : HasColls Cd.coll x) : Has K.kinds Cd e x :=
  has_of_colls (Cd := { Cd with coll := fun _ => True }) (Cd' := Cd) (fun _ _ h => h) (fun _ h => h)
    (tab_hasT hD h hx) hc

/-- A map of a type of `tabK` is related by its kind to what it is lowered to: a table where the
kind is one (`tabAt`), and by its lookups otherwise. -/
theorem tab_vk [LowKeys K τs M] (hr : C.Plain) (hD : DataHas cd Cd K C CT cs ss τ τs M ds)
    (hE : DataFo τ ds K.kinds)
    (hK : ∀ c tps d tps' c', K c tps = some c' → K d tps' = some c' → c = d) {A B : Ty} {e : LK}
    (h : tabK τ ds A B = some e) {y : Value} (hy : Rep cs ss (.MapType A B) y) :
    VK K C e y (lowC cs ss cd K τ τs M (.MapType A B) y) CT := by
  obtain ⟨k, w, hk, hw, -, rfl⟩ := tabK_spec h
  obtain ⟨A', B', es, d, rfl, hd, hes⟩ := rep_map hy
  refine (vk_own hr).mpr ?_
  simp only [lowC, Own.VK]
  have hKeep := let ⟨_, hdE, hE'⟩ := hE
    Own.vk_keepsD (C := C) (CT := CT) hK hE' (ekOf_foK hdE hk)
  have hlk := fun a b hm => (⟨ek_foV hD hE hk (hes a b hm).1,
      (vk_own hr).mp (ek_vk hr hD hE hK hk (hes a b hm).1),
      (vk_own hr).mp (ek_vk hr hD hE hK hw (hes a b hm).2)⟩ :
    FoV a ∧ Own.VK K C _ a (lowC cs ss cd K τ τs M A a) CT ∧
      Own.VK K C _ b (lowC cs ss cd K τ τs M B b) CT)
  have hld := (vk_own hr).mp (ek_vk hr hD hE hK hw hd)
  refine ⟨LowKeys.keyTag A, ?_⟩
  cases hL : Lowered.tabAt (some (erase A)) k
  · exact (mapLooks_none hL).mpr (lookRel_map hKeep hlk hld)
  · exact (mapLooks_some hL).mpr (tabRel_map hKeep (fun _ => tabAt_prim hL)
      (fun a' ha => let ⟨a, hp, r⟩ := Own.vk_tab_pre hL ha; ⟨a, .prim hp, r⟩)
      (fun _ _ r => Own.vk_tab_mem hL r) hlk hld)

/-- `tab_vk` of the normal form of a map. -/
theorem tab_vk_canon [LowKeys K τs M] (hr : C.Plain) (hD : DataHas cd Cd K C CT cs ss τ τs M ds)
    (hE : DataFo τ ds K.kinds)
    (hK : ∀ c tps d tps' c', K c tps = some c' → K d tps' = some c' → c = d) {A B : Ty} {e : LK}
    (h : tabK τ ds A B = some e) {x : Value} (hx : OfTy cs ss (.MapType A B) x) :
    VK K C e x (lowC cs ss cd K τ τs M (.MapType A B) (canonD x)) CT :=
  vk_leftD hr e _ _ _ (tab_vk hr hD hE hK h (rep_canon hx)) (canonD_idem x)

/-- The maps of a type of `tabK` and `tabTyOk` are lowered to maps of the bridge over finite keys. -/
theorem tab_hasV (hF : FoData D) (hD : DataHasV cd K cs ss D τ τs M ds) {A B : Ty} {e : LK}
    (h : tabK τ ds A B = some e) (hok : tabTyOk D τ τs M (.MapType A B) = true) {y : Value}
    (hy : Rep cs ss (.MapType A B) y) :
    HasV D (lowC cs ss cd K τ τs M (.MapType A B) y) (lowTy τs M (.MapType A B)) := by
  obtain ⟨k, w, hk, hw, -, -⟩ := tabK_spec h
  obtain ⟨A', B', es, d, rfl, hd, hes⟩ := rep_map hy
  simp only [tabTyOk, Bool.and_eq_true] at hok
  obtain ⟨⟨⟨⟨hA, hB⟩, hfk⟩, hss⟩, hff⟩ := hok
  simp only [lowC, lowTy, HasV]
  refine ⟨erase_frag (ek_frag hF hA), erase_frag (ek_frag hF hB), ek_frag hF hA, ek_frag hF hB,
    ⟨Or.inr ⟨hfk, hss⟩, ek_eq hF hA, ek_eq hF hB, hff⟩, ek_hasV hF hD hw hB hd,
    hasEs_iff.mpr fun en hen => ?_⟩
  obtain ⟨⟨a, b⟩, hab, rfl⟩ := List.mem_map.mp hen
  exact ⟨ek_hasV hF hD hk hA (hes a b hab).1, ek_hasV hF hD hw hB (hes a b hab).2⟩

/-- The lowered type of a map of `tabK` and `tabTyOk` is compared by the semantics. -/
theorem tab_eq (hF : FoData D) {A B : Ty} (hok : tabTyOk D τ τs M (.MapType A B) = true) :
    EqTy D (lowTy τs M (.MapType A B)) := by
  simp only [tabTyOk, Bool.and_eq_true] at hok
  obtain ⟨⟨⟨⟨hA, hB⟩, -⟩, -⟩, -⟩ := hok
  have h1 := ek_eqTy hF hA
  have h2 := ek_eqTy hF hB
  exact ⟨⟨h1.1, h2.1⟩, .inr ⟨hF, ⟨h1.2, h2.2⟩⟩⟩

/-- The lowered type of a map of `tabK` and `tabTyOk` is one of the bridge, over finite keys. -/
theorem tab_frag (hF : FoData D) {A B : Ty} (hok : tabTyOk D τ τs M (.MapType A B) = true) :
    FragTy D (lowTy τs M (.MapType A B)) := by
  simp only [tabTyOk, Bool.and_eq_true] at hok
  obtain ⟨⟨⟨⟨hA, hB⟩, hfk⟩, hss⟩, hff⟩ := hok
  exact ⟨ek_frag hF hA, ek_frag hF hB, Or.inr ⟨hfk, hss⟩, ek_eq hF hA, ek_eq hF hB, hff⟩

/-! ## Variables of sets and maps -/

/-- The kind of a variable of a set or a map is that of `ekOf`, or that of a map of `tabK`. -/
theorem smKind_cases {T : Ty} {k : LK} (h : smKind τ ds T = some k) :
    ekOf τ ds T = some k ∨ ∃ A B, T = .MapType A B ∧ ekOf τ ds T = none ∧ tabK τ ds A B = some k := by
  cases T with
  | SetType _ => exact .inl h
  | MapType A B =>
    simp only [smKind] at h
    cases he : ekOf τ ds (.MapType A B) with
    | some e => rw [he] at h; exact .inl (by simpa using h)
    | none => rw [he] at h; exact .inr ⟨A, B, rfl, rfl, by simpa using h⟩
  | ADTType s Us =>
    simp only [smKind] at h
    split at h
    · exact .inl h
    · cases h
  | _ => cases h

/-- The kind of the values of a type of sets or maps is that of `smKind`. -/
theorem valK_sm {T : Ty} {k : LK} (hs : smKind τ ds T = some k)
    (hT : ∀ s Us, T ≠ .ADTType s Us) : valK τ ds T = k := by
  cases T with
  | SetType A => simp only [smKind] at hs; simp only [valK, hs, Option.getD_some]
  | MapType A B =>
    simp only [smKind] at hs
    cases he : ekOf τ ds (.MapType A B) with
    | some e => rw [he] at hs; cases hs; simp only [valK, he, Option.getD_some]
    | none => rw [he] at hs; simp only [Option.none_or] at hs; simp only [valK, he, hs, Option.getD_some, Option.getD_none]
  | ADTType s Us => exact absurd rfl (hT s Us)
  | _ => cases hs

/-- The kinds of `smKind` are those of first-order values, maps over keys of a finite tag included. -/
theorem smKind_fovK {E : Id → Bool} (hdE : ∀ s Us e, ekOf τ ds (.ADTType s Us) = some e → foK E e = true)
    {T : Ty} {k : LK} (h : smKind τ ds T = some k) : fovK E k = true := by
  rcases smKind_cases h with he | ⟨A, B, rfl, -, ht⟩
  · exact fovK_of_foK (ekOf_foK hdE he)
  · obtain ⟨k0, w, hk, hw, -, rfl⟩ := tabK_spec ht
    simp only [fovK, fovK_of_foK (ekOf_foK hdE hk), fovK_of_foK (ekOf_foK hdE hw), Bool.and_self]

/-- A variable of the input of a set or a map of `smKind` has the kind of its type. -/
theorem sm_has (hD : DataHas cd Cd K C CT cs ss τ τs M ds) {T : Ty} {k : LK}
    (hs : smKind τ ds T = some k) {v : Value} (hv : OfTy cs ss T v) (hc : HasColls Cd.coll v) :
    Has K.kinds Cd k v := by
  rcases smKind_cases hs with he | ⟨A, B, rfl, -, ht⟩
  · exact ek_has hD he hv hc
  · exact tab_has hD ht hv hc

/-- A variable of the input of a set or a map is related by its kind to its lowering. -/
theorem sm_vk [LowKeys K τs M] (hr : C.Plain) (hD : DataHas cd Cd K C CT cs ss τ τs M ds)
    (hE : DataFo τ ds K.kinds)
    (hK : ∀ c tps d tps' c', K c tps = some c' → K d tps' = some c' → c = d) {T : Ty} {k : LK}
    (hs : smKind τ ds T = some k) {y : Value} (hy : Rep cs ss T y) :
    VK K C k y (lowC cs ss cd K τ τs M T y) CT := by
  rcases smKind_cases hs with he | ⟨A, B, rfl, -, ht⟩
  · exact ek_vk hr hD hE hK he hy
  · exact tab_vk hr hD hE hK ht hy

/-- `sm_vk` of the normal form of a variable. -/
theorem sm_vk_canon [LowKeys K τs M] (hr : C.Plain) (hD : DataHas cd Cd K C CT cs ss τ τs M ds)
    (hE : DataFo τ ds K.kinds)
    (hK : ∀ c tps d tps' c', K c tps = some c' → K d tps' = some c' → c = d) {T : Ty} {k : LK}
    (hs : smKind τ ds T = some k) {x : Value} (hx : OfTy cs ss T x) :
    VK K C k x (lowC cs ss cd K τ τs M T (canonD x)) CT :=
  vk_leftD hr k _ _ _ (sm_vk hr hD hE hK hs (rep_canon hx)) (canonD_idem x)

/-- A variable of the input of a set or a map of elements of `ekOf`, or of a map of `tabK`, has the
kind of its type, and is related by it to its value of the query (`lowerQ`). -/
theorem sm_env [LowKeys K τs M] {fk : Ty → Option LK} (hr : C.Plain) (hD : DataHas cd Cd K C CT cs ss τ τs M ds)
    (hE : DataFo τ ds K.kinds)
    (hK : ∀ c tps d tps' c', K c tps = some c' → K d tps' = some c' → c = d) {T : Ty} {k : LK}
    (hs : smKind τ ds T = some k) {v : Value} (hv : OfTy cs ss T v) (hc : HasColls Cd.coll v) :
    Has K.kinds Cd k v ∧ VK K C k v (lowerQ cs ss cd K τ τs M ds fk T v) CT := by
  refine ⟨sm_has hD hs hv hc, ?_⟩
  simp only [lowerQ, hs, Option.isSome_some, ite_true]
  exact sm_vk hr hD hE hK hs (rep_self hv)

/-- The types of `smTyOk`: of `ekTyOk` where `ekOf` gives the kind, and of `tabTyOk` otherwise. -/
def SmTyOk (D : List Data) (τ τs : List (Id × Id)) (ds : Insts) (M : List (Ty × Id)) (T' : Ty) :
    Prop :=
  (ekOf τ ds T').isSome = true ∧ ekTyOk D τ τs M T' = true ∨
    ekOf τ ds T' = none ∧ tabTyOk D τ τs M T' = true

theorem smTyOk_spec {T' T : Ty} (h : smTyOk D τ τs ds M T' T = true) :
    ∃ k, smKind τ ds T' = some k ∧ T = lowTy τs M T' ∧ SmTyOk D τ τs ds M T' := by
  simp only [smTyOk, Bool.and_eq_true] at h
  obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp h.1.1
  refine ⟨k, hk, (Inox.Lowered.tyEq_eq _ _ _ h.1.2).symm, ?_⟩
  have h2 := h.2
  split at h2
  · next he => exact .inl ⟨he, h2⟩
  · next he => exact .inr ⟨by simpa using he, h2⟩

/-- A variable of the input of a set or a map of `smTyOk` is lowered to a value of its lowered type. -/
theorem sm_hasV_low (hF : FoData D) (hD : DataHasV cd K cs ss D τ τs M ds) {T : Ty} {k : LK}
    (hs : smKind τ ds T = some k) (hok : SmTyOk D τ τs ds M T) {y : Value} (hy : Rep cs ss T y) :
    HasV D (lowC cs ss cd K τ τs M T y) (lowTy τs M T) := by
  rcases smKind_cases hs with he | ⟨A, B, rfl, he, ht⟩
  · rcases hok with ⟨-, hok⟩ | ⟨he', -⟩
    · exact ek_hasV hF hD he hok hy
    · rw [he] at he'; cases he'
  · rcases hok with ⟨he', -⟩ | ⟨-, hok⟩
    · rw [he] at he'; cases he'
    · exact tab_hasV hF hD ht hok hy

/-- The value of the query of a variable of the input of a set or a map is of the type of the
variable of the query. -/
theorem sm_hasV {fk : Ty → Option LK} (hF : FoData D) (hD : DataHasV cd K cs ss D τ τs M ds) {T' T : Ty}
    (hT : smTyOk D τ τs ds M T' T = true) {v : Value} (hv : OfTy cs ss T' v) :
    HasV D (lowerQ cs ss cd K τ τs M ds fk T' v) T := by
  obtain ⟨k, hk, rfl, hok⟩ := smTyOk_spec hT
  simp only [lowerQ, hk, Option.isSome_some, ite_true]
  exact sm_hasV_low hF hD hk hok (rep_self hv)

end Elems
end Inox.Joined
