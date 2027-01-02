/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.Up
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
# The kinds of the fields of the typing functions of instances lowered along the types of their fields

The values of an instance of `Link.rich` have fields of the kinds of their types (`kA`, `Link.fieldKind`),
where the other instances have fields of the kinds of `fieldKindOf`. A typing function of such an instance
(`typFnEntryOk`) needs these kinds to be in those of `fieldKindOf` (`Link.typKinds`), so that a value
lowered at them is lowered at those (`typKinds_vks`), and to be kinds of values that the lowering keeps as
they are (`selfK`), so that a value of the query of a type that `fieldPair` matches with a type of the
input other than a datatype is lowered from itself at the kind of that type (`self_pair`).
-/

namespace Inox.Joined

set_option linter.unusedSectionVars false
variable [Inox.Bridge.FunTyping]

open Inox.Semantics Inox.Bridge Inox.Lowered Logos
open Inox.Encoded (IsPrim)

mutual
/-- The kinds of values that the lowering keeps as they are: the scalars of `PK` but the signed
bit-vectors, sets, maps and tuples of these, and the values of datatypes. -/
def selfK : LK → Bool
  | .int | .bool | .real | .str | .data _ => true
  | .bv s _ => !s
  | .mset _ e => selfK e
  | .mmap _ _ k w => selfK k && selfK w
  | .tuple ks => selfKs ks
  | _ => false
/-- `selfK` of each kind. -/
def selfKs : List LK → Bool
  | [] => true
  | k :: ks => selfK k && selfKs ks
end

/-- The fields `ps` of the values of the instance `i` are of the kinds of their types: neither `i`
nor the datatypes of the fields are of `Link.rich` (`Link.plainKinds`), or `i` is, and the kinds of
its fields (`Link.fieldKind`) are kinds of `selfK` in those of `fieldKindOf`. -/
def Link.typKinds (L : Link) (R : InputRead) (i : Id) (ps : List Param) : Bool :=
  L.plainKinds i ps ||
    (L.rich i && ps.all (fun p => selfK (L.fieldKind R i p))) &&
      Subs (ps.map (L.fieldKind R i)) (ps.map (fieldKindOf L.nm))

/-- The fields lowered at the kinds of `Link.fieldKind` are lowered at those of `fieldKindOf`. -/
theorem typKinds_vks {L : Link} {R : InputRead} {i : Id} {ps : List Param}
    (h : L.typKinds R i ps = true) (hn : noFnParams ps) {K : CMap} {C : Codes} {CT : DCodes}
    {us vs : List Value} (hv : VKs K C (ps.map (L.fieldKind R i)) us vs CT) :
    VKs K C (ps.map (fieldKindOf L.nm)) us vs CT := by
  simp only [Link.typKinds, Bool.or_eq_true, Bool.and_eq_true] at h
  rcases h with h | ⟨-, hs⟩
  · rwa [← fieldKinds_nfn L R (plainKinds_spec h).1 hn (plainKinds_spec h).2]
  · exact vks_sub hs hv

/-- The kind of a field of an instance of `Link.rich` of no function type: that of its type (`kA`),
where it has one, or of `fieldKindOfTy`. -/
theorem fieldKind_rich {L : Link} {R : InputRead} {i f : Id} {T : Ty} (hi : L.rich i = true)
    (h : isFnTy T = false) :
    L.fieldKind R i (.Param f T) =
      (kA L.τ (fun _ _ => true) (fun s tps => L.nm s (erase_all tps)) (fnTyGraph (L.cg R)) T).getD
        (fieldKindOfTy L.nm T) := by
  simp [Link.fieldKind, Link.fieldKind0, hi, h]

/-! ## The kinds of the types of the fields that `fieldPair` matches -/

/-- The types whose values are scalars, sets and maps of these, tuples of scalars (`scalarTups`), or
of datatypes. -/
def eraseSimple : Ty → Bool
  | .IntegerType | .BooleanType | .RealType | .StringType | .BVType _ _ | .ADTType _ _ => true
  | .SetType A => eraseSimple A
  | .MapType A B => eraseSimple A && eraseSimple B
  | .TupleType Ts => scalarTups Ts
  | _ => false

theorem setElemTy_eraseSimple : ∀ {A : Ty}, setElemTy A = true → eraseSimple A = true ∧ erase A = A
  | .IntegerType, _ | .BooleanType, _ | .RealType, _ | .StringType, _ | .BVType _ _, _ =>
    ⟨rfl, rfl⟩
  | .UnitType, h | .CharType, h | .FPType _ _, h | .RoundingModeType, h | .TypeParameter _, h
  | .TupleType _, h | .BagType _, h | .FunctionType _ _, h | .PropType, h | .PiType _ _, h
  | .SigmaType _ _, h | .SetType _, h | .MapType _ _, h | .ADTType _ _, h
  | .RefinementType _ _ _, h => by simp [setElemTy] at h

mutual
/-- The kind of a type whose erasure is of `eraseSimple` is that of its erasure, where the datatypes are
named alike at the erasures of their type arguments. -/
theorem kA_erase {τ : List (Id × Id)} {dom : Id → List Ty → Bool} {nm : Id → List Ty → Id}
    {cg : Ty → Option Id} (hd : ∀ s tps, dom s (erase_all tps) = dom s tps)
    (hn : ∀ s tps, nm s (erase_all tps) = nm s tps) :
    ∀ T : Ty, eraseSimple (erase T) = true → kA τ dom nm cg (erase T) = kA τ dom nm cg T
  | .RefinementType _ U _, h => by
    simp only [erase] at h ⊢
    rw [kA_erase hd hn U h]
    simp only [kA]
  | .SetType A, h => by
    simp only [erase, eraseSimple] at h ⊢
    simp only [kA, kA_erase hd hn A h, erase_erase]
  | .MapType A B, h => by
    simp only [erase, eraseSimple, Bool.and_eq_true] at h ⊢
    simp only [kA, kA_erase hd hn A h.1, kA_erase hd hn B h.2, erase_erase]
  | .TupleType Ts, h => by
    simp only [erase, eraseSimple] at h ⊢
    simp only [kA, kAs_erase hd hn Ts h]
  | .SigmaType ps U, h => by
    rw [erase_sigma] at h ⊢
    simp only [eraseSimple] at h
    rw [kA_sigma]
    simp only [kA, kAs_erase hd hn (param_types ps ++ [U]) h]
  | .ADTType s tps, _ => by simp only [erase, kA, hd, hn]
  | .IntegerType, _ | .BooleanType, _ | .RealType, _ | .StringType, _ | .BVType _ _, _ => rfl
  | .UnitType, h | .CharType, h | .FPType _ _, h | .RoundingModeType, h | .TypeParameter _, h
  | .BagType _, h | .FunctionType _ _, h | .PropType, h | .PiType _ _, h => by
    simp [erase, eraseSimple] at h
termination_by T => 2 * sizeOf T
decreasing_by all_goals sigma_dec
/-- `kA_erase` of each type of a tuple of `scalarTups`. -/
theorem kAs_erase {τ : List (Id × Id)} {dom : Id → List Ty → Bool} {nm : Id → List Ty → Id}
    {cg : Ty → Option Id} (hd : ∀ s tps, dom s (erase_all tps) = dom s tps)
    (hn : ∀ s tps, nm s (erase_all tps) = nm s tps) :
    ∀ Ts : List Ty, scalarTups (erase_all Ts) = true →
      kAs τ dom nm cg (erase_all Ts) = kAs τ dom nm cg Ts
  | [], _ => rfl
  | T :: Ts, h => by
    simp only [erase_all] at h ⊢
    obtain ⟨h1, h2⟩ := scalarTups_cons h
    have hT : eraseSimple (erase T) = true := by
      rcases h2 with h2 | ⟨As, h3, h4⟩
      · exact (setElemTy_eraseSimple h2).1
      · rw [h3]; exact h4
    simp only [kAs, kA_erase hd hn T hT, kAs_erase hd hn Ts h1]
termination_by Ts => 2 * sizeOf Ts - 1
decreasing_by all_goals sigma_dec
end

/-- `kA` goes through refinements. -/
theorem kA_baseTy {τ : List (Id × Id)} {dom : Id → List Ty → Bool} {nm : Id → List Ty → Id}
    {cg : Ty → Option Id} : ∀ T : Ty, kA τ dom nm cg (baseTy T) = kA τ dom nm cg T
  | .RefinementType _ U _ => by simp only [baseTy, kA]; exact kA_baseTy U
  | .IntegerType | .BooleanType | .RealType | .StringType | .BVType _ _ | .ADTType _ _
  | .UnitType | .CharType | .FPType _ _ | .RoundingModeType | .TypeParameter _
  | .TupleType _ | .BagType _ | .FunctionType _ _ | .PropType | .PiType _ _
  | .SigmaType _ _ | .SetType _ | .MapType _ _ => rfl

/-- `fieldKindOfTy` goes through refinements. -/
theorem fieldKindOfTy_baseTy (nm : Id → List Ty → Id) :
    ∀ T : Ty, fieldKindOfTy nm (baseTy T) = fieldKindOfTy nm T
  | .RefinementType _ U _ => by simp only [baseTy, fieldKindOfTy]; exact fieldKindOfTy_baseTy nm U
  | .IntegerType | .BooleanType | .RealType | .StringType | .BVType _ _ | .ADTType _ _
  | .UnitType | .CharType | .FPType _ _ | .RoundingModeType | .TypeParameter _
  | .TupleType _ | .BagType _ | .FunctionType _ _ | .PropType | .PiType _ _
  | .SigmaType _ _ | .SetType _ | .MapType _ _ => rfl

/-- A value of a refinement is of the type that it refines, and so of the base of the chain. -/
theorem has_type_baseTy {O : Oracle} (hO : O.Sound) {P : Program} (hTW : O.TypingWF P) :
    ∀ (T : Ty) {env : Env} {v : Value}, O.has_type P env v T = true →
      O.has_type P env v (baseTy T) = true
  | .RefinementType _ U _, env, v, h => by
    (rw [(hTW.so hO).has_type] at h <;> try twf)
    simp only [Bool.and_eq_true] at h
    exact has_type_baseTy hO hTW U h.1
  | .IntegerType, _, _, h | .BooleanType, _, _, h | .RealType, _, _, h | .StringType, _, _, h
  | .BVType _ _, _, _, h | .ADTType _ _, _, _, h | .UnitType, _, _, h | .CharType, _, _, h
  | .FPType _ _, _, _, h | .RoundingModeType, _, _, h | .TypeParameter _, _, _, h
  | .TupleType _, _, _, h | .BagType _, _, _, h | .FunctionType _ _, _, _, h | .PropType, _, _, h
  | .PiType _ _, _, _, h | .SigmaType _ _, _, _, h | .SetType _, _, _, h | .MapType _ _, _, _, h => h

theorem baseTy_not_ref : ∀ (T : Ty) (y : Id) (U : Ty) (p : Expr), baseTy T ≠ .RefinementType y U p
  | .RefinementType _ U _ => by simp only [baseTy]; exact baseTy_not_ref U
  | .IntegerType | .BooleanType | .RealType | .StringType | .BVType _ _ | .ADTType _ _
  | .UnitType | .CharType | .FPType _ _ | .RoundingModeType | .TypeParameter _
  | .TupleType _ | .BagType _ | .FunctionType _ _ | .PropType | .PiType _ _
  | .SigmaType _ _ | .SetType _ | .MapType _ _ => by simp [baseTy]

theorem fieldPair_ref_right {F : List FunDef} {M : List (Id × List Ty × Id)} {T T' : Ty}
    (hT : ∀ y U p, T ≠ .RefinementType y U p) (h : fieldPair F M T T' = true) : baseTy T' = T' := by
  cases T' with
  | RefinementType y U p =>
    cases T with
    | RefinementType => exact absurd rfl (hT _ _ _)
    | _ => simp [fieldPair] at h
  | _ => rfl

/-- The types that `fieldPair` matches are matched without their refinements. -/
theorem fieldPair_base {F : List FunDef} {M : List (Id × List Ty × Id)} :
    ∀ (T T' : Ty), fieldPair F M T T' = true → fieldPair F M (baseTy T) (baseTy T') = true
  | .RefinementType y T0 p, T', h => by
    cases T' with
    | RefinementType y' T0' p' =>
      simp only [fieldPair, Bool.or_eq_true, Bool.and_eq_true] at h
      simp only [baseTy]
      rcases h with ⟨-, h⟩ | ⟨-, h⟩
      · exact fieldPair_base T0 T0' h
      · split at h
        · simp only [Bool.and_eq_true] at h
          have := fieldPair_base _ _ h.2
          simpa only [baseTy] using this
        · exact fieldPair_base T0 T0' h
    | _ => simp [fieldPair] at h
  | .IntegerType, T', h | .BooleanType, T', h | .RealType, T', h | .StringType, T', h
  | .BVType _ _, T', h | .ADTType _ _, T', h | .UnitType, T', h | .CharType, T', h
  | .FPType _ _, T', h | .RoundingModeType, T', h | .TypeParameter _, T', h
  | .TupleType _, T', h | .BagType _, T', h | .FunctionType _ _, T', h | .PropType, T', h
  | .PiType _ _, T', h | .SigmaType _ _, T', h | .SetType _, T', h | .MapType _ _, T', h => by
    rw [fieldPair_ref_right (by simp) h]
    exact h

/-- The types that `fieldPair` matches with types of Logos have erasures of `eraseSimple`. -/
theorem fieldPair_eraseSimple {F : List FunDef} {M : List (Id × List Ty × Id)} {T T' : Ty}
    (h : fieldPair F M T T' = true) : eraseSimple (erase T) = true := by
  rw [erase_baseTy]
  have h := fieldPair_base T T' h
  have hnr := baseTy_not_ref T
  generalize baseTy T = B at h hnr ⊢
  generalize baseTy T' = B' at h
  cases B with
  | IntegerType | BooleanType | RealType | StringType | BVType _ _ | ADTType _ _ => rfl
  | SetType A =>
    cases B' with
    | SetType A' =>
      simp only [fieldPair] at h
      obtain ⟨rfl, hA⟩ := setElemPair_spec h
      obtain ⟨h1, h2⟩ := setElemTy_eraseSimple hA
      simp only [erase, eraseSimple, h2, h1]
    | _ => simp [fieldPair] at h
  | MapType A B =>
    cases B' with
    | MapType A' B' =>
      simp only [fieldPair, Bool.and_eq_true] at h
      obtain ⟨rfl, hA⟩ := setElemPair_spec h.1
      obtain ⟨rfl, hB⟩ := setElemPair_spec h.2
      obtain ⟨h1, h2⟩ := setElemTy_eraseSimple hA
      obtain ⟨h3, h4⟩ := setElemTy_eraseSimple hB
      simp only [erase, eraseSimple, h2, h1, h3, h4, Bool.and_self]
    | _ => simp [fieldPair] at h
  | TupleType As =>
    cases B' with
    | TupleType As' =>
      simp only [fieldPair] at h
      obtain ⟨rfl, hs⟩ := scalarTupPairs_eq _ _ h
      simp only [erase, eraseSimple, scalarTups_erase _ hs, hs]
    | _ => simp [fieldPair] at h
  | RefinementType y U p => exact absurd rfl (hnr y U p)
  | _ => cases B' <;> simp [fieldPair] at h

/-! ## The values of the query of the types that `fieldPair` matches with scalars, sets and maps -/

/-- The values of a scalar type of `setElemTy`, of a kind of `selfK`, are those of a kind of `PK`. -/
theorem self_prim {O : Oracle} (hO : O.Sound) {P : Program} (hTW : O.TypingWF P) {τ : List (Id × Id)}
    {dom : Id → List Ty → Bool} {nm : Id → List Ty → Id} {cg : Ty → Option Id} :
    ∀ {A : Ty} {e : LK}, setElemTy A = true → kA τ dom nm cg A = some e → selfK e = true →
      ∃ p : PK, e = p.lk ∧ ∀ env x, O.has_type P env x A = true → p.ofV x
  | .IntegerType, e, _, hk, _ => by
    simp only [kA, Option.some.injEq] at hk
    subst hk
    refine ⟨.int, rfl, fun env x h => ?_⟩
    (rw [(hTW.so hO).has_type] at h <;> try twf)
    cases x <;> simp at h
    exact ⟨_, rfl⟩
  | .BooleanType, e, _, hk, _ => by
    simp only [kA, Option.some.injEq] at hk
    subst hk
    refine ⟨.bool, rfl, fun env x h => ?_⟩
    (rw [(hTW.so hO).has_type] at h <;> try twf)
    cases x <;> simp at h
    exact ⟨_, rfl⟩
  | .RealType, e, _, hk, _ => by
    simp only [kA, Option.some.injEq] at hk
    subst hk
    refine ⟨.real, rfl, fun env x h => ?_⟩
    (rw [(hTW.so hO).has_type] at h <;> try twf)
    cases x <;> simp at h
    exact ⟨_, _, rfl, by simpa [RealOk] using h⟩
  | .StringType, e, _, hk, _ => by
    simp only [kA, Option.some.injEq] at hk
    subst hk
    refine ⟨.str, rfl, fun env x h => ?_⟩
    (rw [(hTW.so hO).has_type] at h <;> try twf)
    cases x <;> simp at h
    exact ⟨_, rfl, (valid_chars_iff _).mp h⟩
  | .BVType s w, e, _, hk, hs => by
    simp only [kA] at hk
    split at hk
    · next hw =>
      simp only [Option.some.injEq] at hk
      subst hk
      cases s with
      | true => simp [selfK] at hs
      | false =>
        refine ⟨.bv false w, rfl, fun env x h => ?_⟩
        (rw [(hTW.so hO).has_type] at h <;> try twf)
        cases x <;> simp at h
        obtain ⟨⟨rfl, rfl⟩, h0, h1⟩ := h
        exact ⟨_, rfl, hw, h0, by rw [← pow2_eq hw.le]; exact h1⟩
    · cases hk
  | .UnitType, _, h, _, _ | .CharType, _, h, _, _ | .FPType _ _, _, h, _, _
  | .RoundingModeType, _, h, _, _ | .TypeParameter _, _, h, _, _ | .TupleType _, _, h, _, _
  | .BagType _, _, h, _, _ | .FunctionType _ _, _, h, _, _ | .PropType, _, h, _, _
  | .PiType _ _, _, h, _, _ | .SigmaType _ _, _, h, _, _ | .SetType _, _, h, _, _
  | .MapType _ _, _, h, _, _ | .ADTType _ _, _, h, _, _ | .RefinementType _ _ _, _, h, _, _ => by
    simp [setElemTy] at h

/-- The lowerings at a primitive kind are the values of the kind themselves. -/
theorem pk_vk {K : CMap} {C : Codes} {CT : DCodes} {p : PK} {v v' : Value} :
    VK K C p.lk v v' CT ↔ p.ofV v ∧ v' = v := by
  cases p <;> simp only [PK.lk, VK, PK.ofV]

theorem pk_isPrim {p : PK} {v : Value} (h : p.ofV v) : IsPrim v = true := by
  cases p with
  | real => obtain ⟨_, _, rfl, -⟩ := h; rfl
  | bv | str => obtain ⟨_, rfl, -⟩ := h; rfl
  | _ => obtain ⟨_, rfl⟩ := h; rfl

/-- A set of primitive values of one kind is lowered to itself. -/
theorem pk_mset_vk {K : CMap} {C : Codes} {CT : DCodes} {p : PK} {A : Option Ty} {B B' : Ty}
    {xs : List Value} (h : ∀ x ∈ xs, p.ofV x) :
    VK K C (.mset A p.lk) (.SetV B xs) (.SetV B' xs) CT := by
  simp only [VK]
  exact ⟨fun x hx => ⟨x, hx, pk_vk.mpr ⟨h x hx, rfl⟩⟩, fun x hx => ⟨x, hx, pk_vk.mpr ⟨h x hx, rfl⟩⟩⟩

theorem pk_repVE {rep : Id → List Ty → List Value → List Value} : ∀ {es : List MapEntry},
    (∀ a b, MapEntry.MapEntry a b ∈ es → IsPrim a = true ∧ IsPrim b = true) → RepVE rep es es
  | [], _ => .nil
  | .MapEntry _ _ :: _, h =>
    .cons (.leaf (isLeaf_prim (h _ _ (.head _)).1)) (.leaf (isLeaf_prim (h _ _ (.head _)).2))
      (pk_repVE fun a b hm => h a b (.tail _ hm))

theorem pk_own_vk {K : CMap} {C : Codes} {CT : DCodes} {p : PK} {v v' : Value} :
    Own.VK K C p.lk v v' CT ↔ p.ofV v ∧ v' = v := by
  cases p <;> simp only [PK.lk, Own.VK, PK.ofV]

/-- The keys of the tables of a kind of `PK` are values of the kind. -/
theorem pk_tab {p : PK} {A : Option Ty} {L : List Value} (h : tabAt A p.lk = some L) :
    ∀ a ∈ L, p.ofV a := by
  simp only [tabAt] at h
  split at h
  · next hb =>
    cases h
    intro a ha
    cases p <;> simp only [PK.lk, tabAtB, LK.isTab, Bool.and_false, Bool.false_eq_true] at hb
    · simp only [PK.lk, LK.tabKeys, tagKeys, List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl <;> exact ⟨_, rfl⟩
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
      simp only [PK.lk, LK.tabKeys, tagKeys, List.mem_map, List.mem_range] at ha
      obtain ⟨i, hi, rfl⟩ := ha
      exact ⟨_, rfl, hb.2, Int.natCast_nonneg i, by
        have : ((i : Nat) : Int) < ((2 ^ _ : Nat) : Int) := Int.ofNat_lt.mpr hi
        simpa using this⟩
  · cases h

/-- A map of primitive keys and values of one kind each is lowered to itself, where the lowering gives
its stored type of keys (`CMap.KeyTag`). -/
theorem pk_mmap_vk {K : CMap} {C : Codes} {CT : DCodes} {p q : PK} {A B : Option Ty}
    {A1 B1 A2 B2 : Ty} {es : List MapEntry} {d : Value}
    (h : ∀ a b, MapEntry.MapEntry a b ∈ es → p.ofV a ∧ q.ofV b) (hd : q.ofV d)
    (hT : K.KeyTag A A2) : VK K C (.mmap A B p.lk q.lk) (.MapV A1 B1 es d) (.MapV A2 B2 es d) CT := by
  simp only [VK]
  have hm : ∀ a, q.ofV (mget es d a) := fun a => by
    rcases mget_mem es d a with h' | ⟨_, hm, -⟩
    · rw [h']; exact hd
    · exact (h _ _ hm).2
  have hk : ∀ a ∈ entryKeys es, p.ofV a := fun a ha => by
    obtain ⟨w, hm⟩ := entryKeys_mem ha
    exact (h _ _ hm).1
  refine ⟨_, .map (pk_repVE fun a b hm => ⟨pk_isPrim (h a b hm).1, pk_isPrim (h a b hm).2⟩)
    (.leaf (isLeaf_prim (pk_isPrim hd))), ?_⟩
  simp only [Own.VK]
  refine ⟨hT, ?_⟩
  cases hL : tabAt A p.lk with
  | none =>
    exact (mapLooks_none hL).mpr ⟨pk_own_vk.mpr ⟨hd, rfl⟩,
      fun a ha _ => ⟨a, pk_own_vk.mpr ⟨hk a ha, rfl⟩, pk_own_vk.mpr ⟨hm a, rfl⟩⟩,
      fun a ha => ⟨a, .prim (pk_isPrim (hk a ha)), pk_own_vk.mpr ⟨hk a ha, rfl⟩,
        pk_own_vk.mpr ⟨hm a, rfl⟩⟩,
      fun a b hab => ⟨b, pk_own_vk.mpr ⟨(h a b hab).2, rfl⟩⟩⟩
  | some L =>
    have hLp := pk_tab hL
    refine (mapLooks_some hL).mpr ((tabRel_iff (fun a ha => pk_isPrim (hLp a ha))).mpr
      ⟨fun a ha => ⟨a, .prim (pk_isPrim (hLp a ha)), pk_own_vk.mpr ⟨hLp a ha, rfl⟩,
        pk_own_vk.mpr ⟨hm a, rfl⟩⟩,
      fun a ha _ => ⟨a, ?_, pk_own_vk.mpr ⟨hk a ha, rfl⟩, pk_own_vk.mpr ⟨hm a, rfl⟩⟩,
      fun a ha => ?_, ⟨d, pk_own_vk.mpr ⟨hd, rfl⟩⟩,
      fun a b hab => ⟨b, pk_own_vk.mpr ⟨(h a b hab).2, rfl⟩⟩⟩)
    · exact Own.vk_tab_mem (K := K) (C := C) (CT := CT) hL (pk_own_vk.mpr ⟨hk a ha, rfl⟩)
    · exact .inl (Own.vk_tab_mem (K := K) (C := C) (CT := CT) hL (pk_own_vk.mpr ⟨hk a ha, rfl⟩))

/-- A value of a kind of `PK` is of that kind. -/
theorem has_pk {T : Id → List Ty → Option (Id × List LK)} {Cd : Vals} :
    ∀ {p : PK} {v : Value}, p.ofV v → Has T Cd p.lk v
  | .int, _, ⟨_, rfl⟩ => .int _
  | .bool, _, ⟨_, rfl⟩ => .bool _
  | .real, _, ⟨_, _, rfl, h⟩ => .real h
  | .bv _ _, _, ⟨_, rfl, h⟩ => .bv h
  | .str, _, ⟨_, rfl, h⟩ => .str h

/-- A value of a scalar type of `setElemTy`, of a kind of `selfK`, is lowered from itself at this kind,
and is of it. -/
theorem self_scalar {O : Oracle} (hO : O.Sound) {P : Program} (hTQ : O.TypingWF P)
    {T : Id → List Ty → Option (Id × List LK)} {Cd : Vals} {K : CMap} {C : Codes} {CT : DCodes}
    {τ : List (Id × Id)} {dom : Id → List Ty → Bool} {nm : Id → List Ty → Id} {cg : Ty → Option Id}
    {B : Ty} {env : Env} {v : Value} {k : LK} (hB : setElemTy B = true) (hv : O.has_type P env v B = true)
    (hk : kA τ dom nm cg B = some k) (hs : selfK k = true) :
    VK K C k v v CT ∧ Has T Cd k v ∧ ∀ c tps vs, v ≠ .ADTV c tps vs := by
  obtain ⟨p, rfl, hp⟩ := self_prim hO hTQ hB hk hs
  have h := hp env v hv
  refine ⟨pk_vk.mpr ⟨h, rfl⟩, has_pk h, fun c tps vs he => ?_⟩
  subst he
  simpa [IsPrim] using pk_isPrim h

/-- A tuple of the query of types of `scalarTups`, of kinds of `selfK`, is lowered from itself at these
kinds, and is of them. -/
theorem self_tup {O : Oracle} (hO : O.Sound) {P : Program} (hTQ : O.TypingWF P)
    {T : Id → List Ty → Option (Id × List LK)} {Cd : Vals} {K : CMap} {C : Codes} {CT : DCodes}
    {τ : List (Id × Id)} {dom : Id → List Ty → Bool} {nm : Id → List Ty → Id} {cg : Ty → Option Id}
    {env : Env} : ∀ (As : List Ty) (ks : List LK) (vs : List Value), scalarTups As = true →
      kAs τ dom nm cg As = some ks → selfKs ks = true →
      List.Forall₂ (fun v t => O.has_type P env v t = true) vs As →
      VKs K C ks vs vs CT ∧ Has T Cd (.tuple ks) (.TupleV vs)
  | [], ks, vs, _, hk, _, hf => by
    simp only [kAs, Option.some.injEq] at hk
    subst hk
    cases hf
    exact ⟨by simp only [VKs], .tupleNil⟩
  | A :: As, ks, vs, hsc, hk, hs, hf => by
    cases hf with
    | cons hv hvs =>
    rename_i v vs
    simp only [kAs] at hk
    split at hk
    · next k ks' hka hkas =>
      cases hk
      simp only [selfKs, Bool.and_eq_true] at hs
      obtain ⟨hsc1, hsc2⟩ := scalarTups_cons hsc
      have ih := self_tup hO hTQ (T := T) (Cd := Cd) (K := K) (C := C) (CT := CT) As ks' vs hsc1
        hkas hs.2 hvs
      rcases hsc2 with hA | ⟨Bs, rfl, hB⟩
      · obtain ⟨a, b, -⟩ := self_scalar hO hTQ (T := T) (Cd := Cd) (K := K) (C := C) (CT := CT)
          hA hv hka hs.1
        exact ⟨⟨a, ih.1⟩, .tupleCons b ih.2⟩
      · simp only [kA, Option.map_eq_some_iff] at hka
        obtain ⟨ks2, hks2, rfl⟩ := hka
        obtain ⟨ws, rfl, hws⟩ := (Inox.Lowered.has_type_tuple hO hTQ).1 hv
        have hs1 : selfKs ks2 = true := by simpa only [selfK] using hs.1
        obtain ⟨a, b⟩ := self_tup hO hTQ (T := T) (Cd := Cd) (K := K) (C := C) (CT := CT) Bs ks2 ws hB
          hks2 hs1 hws
        exact ⟨⟨by simpa only [VK] using a, ih.1⟩, .tupleCons b ih.2⟩
    · cases hk

/-- A value of the query of a type that `fieldPair` matches with a type `B` of the input other than a
datatype or a refinement, of a kind of `B` of `selfK`, is lowered from itself at this kind, and is of
it, where `Cd.coll` holds of what the semantics finds distinct. It is no value of a datatype. -/
theorem self_pair {O : Oracle} (hO : O.Sound) {P Ps : Program} (hTQ : O.TypingWF P)
    {T : Id → List Ty → Option (Id × List LK)} {Cd : Vals} (hcoll : ∀ xs, Dist O Ps xs → Cd.coll xs)
    {K : CMap} {C : Codes} {CT : DCodes} {τ : List (Id × Id)} {dom : Id → List Ty → Bool}
    {nm : Id → List Ty → Id} {cg : Ty → Option Id} {F : List FunDef} {M : List (Id × List Ty × Id)} :
    ∀ (B T' : Ty) (env : Env) (v : Value), fieldPair F M B T' = true →
      (∀ s Ts, B ≠ .ADTType s Ts) → (∀ y U p, B ≠ .RefinementType y U p) →
      O.has_type P env v T' = true → ∀ k, kA τ dom nm cg B = some k → selfK k = true →
      VK K C k v v CT ∧ Has T Cd k v ∧ ∀ c tps vs, v ≠ .ADTV c tps vs
  | .ADTType s Ts, _, _, _, _, hB, _, _, _, _, _ => absurd rfl (hB s Ts)
  | .RefinementType y U p, _, _, _, _, _, hB, _, _, _, _ => absurd rfl (hB y U p)
  | .SetType A, T', env, v, hp, _, _, hv, k, hk, hs => by
    cases T' with
    | SetType A' =>
      simp only [fieldPair] at hp
      obtain ⟨rfl, hA⟩ := setElemPair_spec hp
      simp only [kA, Option.map_eq_some_iff] at hk
      obtain ⟨e, he, rfl⟩ := hk
      obtain ⟨q, rfl, hq⟩ := self_prim hO hTQ hA he hs
      obtain ⟨b, xs, rfl, hb, hxs, fuel, hd⟩ := (Inox.Lowered.has_type_set hO hTQ).1 hv
      have hx : ∀ x ∈ xs, q.ofV x := fun x hx => hq _ x (hxs x hx)
      refine ⟨pk_mset_vk hx, .mset (fun x hx' => has_pk (hx x hx')) ?_
        (prims_distinct_of_values hO.toSoundRest hd) (hcoll xs ⟨fuel, ?_⟩), by simp⟩
      · rintro _ ⟨⟩
        rw [hb, resolve_setElemTy hO _ hA]
      · rw [distinct_values_prims hO (P' := P) fun x hx' => pk_isPrim (hx x hx')]
        exact hd
    | _ => simp [fieldPair] at hp
  | .MapType A B, T', env, v, hp, _, _, hv, k, hk, hs => by
    cases T' with
    | MapType A' B' =>
      simp only [fieldPair, Bool.and_eq_true] at hp
      obtain ⟨rfl, hA⟩ := setElemPair_spec hp.1
      obtain ⟨rfl, hB⟩ := setElemPair_spec hp.2
      simp only [kA] at hk
      split at hk
      · next ka kb hka hkb =>
        simp only [Option.some.injEq] at hk
        subst hk
        simp only [selfK, Bool.and_eq_true] at hs
        obtain ⟨p, rfl, hpA⟩ := self_prim hO hTQ hA hka hs.1
        obtain ⟨q, rfl, hqB⟩ := self_prim hO hTQ hB hkb hs.2
        obtain ⟨kt, vt, xs, d, rfl, hkt, hvt, hd, hxs, fuel, hdist⟩ :=
          (Inox.Lowered.has_type_map hO hTQ).1 hv
        have hx : ∀ a b, MapEntry.MapEntry a b ∈ xs → p.ofV a ∧ q.ofV b :=
          fun a b hab => ⟨hpA _ a (hxs a b hab).1, hqB _ b (hxs a b hab).2⟩
        have hkp : ∀ x ∈ map_keys xs, IsPrim x = true := map_keys_prims fun a b hab =>
          pk_isPrim (hx a b hab).1
        have hsA : StoredAt (some (erase A)) kt := by
          rintro _ ⟨⟩
          rw [hkt, resolve_setElemTy hO _ hA]
        have hsB : StoredAt (some (erase B)) vt := by
          rintro _ ⟨⟩
          rw [hvt, resolve_setElemTy hO _ hB]
        refine ⟨pk_mmap_vk hx (hqB _ d hd) (K.keyTag_stored hsA),
          .mmap (fun a b hab => has_pk (hx a b hab).1) (fun a b hab => has_pk (hx a b hab).2)
            (has_pk (hqB _ d hd)) hsA hsB (prims_distinct_of_values hO.toSoundRest hdist)
            (hcoll _ ⟨fuel, ?_⟩), by simp⟩
        rw [distinct_values_prims hO (P' := P) hkp]
        exact hdist
      · cases hk
    | _ => simp [fieldPair] at hp
  | .IntegerType, T', env, v, hp, _, _, hv, k, hk, hs => by
    cases T' <;> simp [fieldPair] at hp
    exact self_scalar hO hTQ rfl hv hk hs
  | .BooleanType, T', env, v, hp, _, _, hv, k, hk, hs => by
    cases T' <;> simp [fieldPair] at hp
    exact self_scalar hO hTQ rfl hv hk hs
  | .RealType, T', env, v, hp, _, _, hv, k, hk, hs => by
    cases T' <;> simp [fieldPair] at hp
    exact self_scalar hO hTQ rfl hv hk hs
  | .StringType, T', env, v, hp, _, _, hv, k, hk, hs => by
    cases T' <;> simp [fieldPair] at hp
    exact self_scalar hO hTQ rfl hv hk hs
  | .BVType _ _, T', env, v, hp, _, _, hv, k, hk, hs => by
    cases T' <;> simp [fieldPair] at hp
    obtain ⟨rfl, rfl⟩ := hp
    exact self_scalar hO hTQ rfl hv hk hs
  | .TupleType As, T', env, v, hp, _, _, hv, k, hk, hs => by
    cases T' with
    | TupleType As' =>
      simp only [fieldPair] at hp
      obtain ⟨rfl, hsc⟩ := scalarTupPairs_eq _ _ hp
      simp only [kA, Option.map_eq_some_iff] at hk
      obtain ⟨ks, hks, rfl⟩ := hk
      obtain ⟨vs, rfl, hvs⟩ := (Inox.Lowered.has_type_tuple hO hTQ).1 hv
      obtain ⟨h1, h2⟩ := self_tup hO hTQ (T := T) (Cd := Cd) (K := K) (C := C) (CT := CT) As ks vs hsc
        hks (by simpa only [selfK] using hs) hvs
      exact ⟨by simpa only [VK] using h1, h2, by simp⟩
    | _ => simp [fieldPair] at hp
  | .UnitType, T', _, _, hp, _, _, _, _, _, _ | .CharType, T', _, _, hp, _, _, _, _, _, _
  | .FPType _ _, T', _, _, hp, _, _, _, _, _, _ | .RoundingModeType, T', _, _, hp, _, _, _, _, _, _
  | .TypeParameter _, T', _, _, hp, _, _, _, _, _, _
  | .BagType _, T', _, _, hp, _, _, _, _, _, _ | .FunctionType _ _, T', _, _, hp, _, _, _, _, _, _
  | .PropType, T', _, _, hp, _, _, _, _, _, _ | .PiType _ _, T', _, _, hp, _, _, _, _, _, _
  | .SigmaType _ _, T', _, _, hp, _, _, _, _, _, _ => by
    cases T' <;> simp [fieldPair] at hp

end Inox.Joined
