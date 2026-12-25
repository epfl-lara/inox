/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.EncodesSubst
public import Inox.KeyTy
public import Inox.KeyKinds

@[expose] public section

/-! # Substitutions of elements keep the types of keys that the checks accept (`keyTyOk`) -/

namespace Inox.Encoded
open Inox.Semantics Inox.Typing

/-- Substitutions of elements keep the types of keys. -/
theorem keyTyOk_subst (σ : KSub) : ∀ {k : Kind} {t : Ty}, keyTyOk k t = true →
    keyTyOk (σ.kind k) t = true
  | .elem _, _, h | .other _, _, h => by simp [keyTyOk, fixedKind] at h
  | .int, _, h | .bool, _, h | .prim _, _, h | .adt _, _, h | .param _, _, h | .prop, _, h => by
    simpa only [KSub.kind] using h
  | .bag _, _, h | .tuple _, _, h | .fn _ _, _, h | .set _, _, h | .app _ _, _, h | .map _ _, _, h => by
    simpa [keyTyOk, keyTyIn, fixedKind, keyTyOf, KSub.kind] using h

theorem keyTyOk_refine {k : Kind} {x : Id} {t : Ty} {p : Expr} :
    keyTyOk k (.RefinementType x t p) = keyTyOk k t := by
  simp only [keyTyOk, keyTyIn, erase, keyInfTy]

theorem keyTyOkT_refine {x : Id} {t : Ty} {p : Expr} :
    keyTyOkT (.RefinementType x t p) = keyTyOkT t := by
  simp only [keyTyOkT, erase, keyInfTy]

/-- The written types of keys of `keyTyOkT` are types of keys of the kinds that the encoder gives them,
under any substitution of their type parameters. -/
theorem keyTyOkT_kind (K : EncCfg) (sub : List Param) : ∀ {t : Ty}, keyTyOkT t = true →
    keyTyOk (kindOf K (erase (subst_type sub t))) t = true
  | .RefinementType x t p, h => by
    rw [keyTyOkT_refine] at h
    rw [keyTyOk_refine]
    simpa only [subst_type, erase] using keyTyOkT_kind K sub h
  | .IntegerType, _ | .BooleanType, _ | .UnitType, _ | .CharType, _ | .RealType, _ | .StringType, _
  | .BVType _ _, _ | .RoundingModeType, _ => by
    simp [subst_type, erase, kindOf, keyTyOk, keyTyIn, fixedKind, keyTyOf, isBaseTy]
  | .TupleType ts, h | .SetType _, h | .MapType _ _, h => by
    simp only [keyTyOkT, erase] at h
    simp [subst_type, erase, kindOf, keyTyOk, keyTyIn, fixedKind, keyTyOf, h]
  | .FPType _ _, h | .TypeParameter _, h | .BagType _, h | .ADTType _ _, h | .FunctionType _ _, h
  | .PiType _ _, h | .SigmaType _ _, h | .PropType, h => by
    simp [keyTyOkT, erase, keyInfTy] at h

mutual
/-- Substitutions of elements keep the kinds with functions or propositions in them. -/
theorem foK_kind_false (σ : KSub) : ∀ {k : Kind}, foK k = false → foK (σ.kind k) = false
  | .fn _ _, _ => by simp [foKind]
  | .prop, _ => by simp [foKind]
  | .app _ ks, h => by
    simp only [foKind, Bool.true_and] at h; simp only [KSub.kind_app, foKind, Bool.true_and]
    rw [← KSub.kinds_eq]; exact foKs_kind_false σ h
  | .tuple ks, h => by
    simp only [foKind] at h; simp only [KSub.kind_tuple, foKind]
    rw [← KSub.kinds_eq]; exact foKs_kind_false σ h
  | .set k, h => by simp only [foKind] at h; simp only [KSub.kind_set, foKind]; exact foK_kind_false σ h
  | .map k v, h => by
    simp only [foKind, Bool.and_eq_false_iff] at h
    simp only [KSub.kind_map, foKind, Bool.and_eq_false_iff]
    exact h.imp (foK_kind_false σ) (foK_kind_false σ)
  | .adt _, h | .elem _, h | .int, h | .bool, h | .bag _, h | .prim _, h | .param _, h
  | .other _, h => by simp [foKind] at h
termination_by k => sizeOf k
theorem foKs_kind_false (σ : KSub) : ∀ {ks : List Kind}, foKs ks = false → foKs (σ.kinds ks) = false
  | [], h => by simp [foKinds] at h
  | k :: ks, h => by
    simp only [foKinds, Bool.and_eq_false_iff] at h
    simp only [KSub.kinds, foKinds, Bool.and_eq_false_iff]
    exact h.imp (foK_kind_false σ) (foKs_kind_false σ)
termination_by ks => sizeOf ks
end

theorem KSub.bagKds (σ : KSub) {ks : List Kind} (h : ks.all bagKd = true) : (ks.map σ.kind).all bagKd = true := by
  simp only [List.all_map, List.all_eq_true, Function.comp_apply] at h ⊢
  intro k hk
  have := h k hk
  cases k <;> simp_all [bagKd, KSub.kind]

section
variable (σ : KSub) {ar : Id → Option Nat} {pk : Kind} {ek : Nat → Kind} {E E' : Nat → Ty → Prop}
  (hpk : σ.kind pk = pk) (hE : ∀ i t, E i t → E' (σ.bag i) t)
  (hek : ∀ i t, E i t → σ.kind (ek i) = ek (σ.bag i) ∨ σ.kind (ek i) = .elem (σ.bag i))
  (hel : ∀ i t, E i t → σ.elem i = ek (σ.bag i) ∨ σ.elem i = .elem (σ.bag i))
include hpk hE hek hel

omit hpk hek hel in
private theorem kty_leaf {i : Nat} {t : Ty} (h : E i t) {k : Kind}
    (hk : k = ek (σ.bag i) ∨ k = .elem (σ.bag i)) : KTy ar pk ek E' k t := by
  rcases hk with rfl | rfl
  · exact .elem (hE _ _ h)
  · exact .elemK (hE _ _ h)

set_option linter.unusedSectionVars false in
mutual
/-- Substitutions of elements keep the types of keys of `KTy`, where they keep the kinds of the elements. -/
theorem KTy.subst : ∀ {k : Kind} {t : Ty}, KTy ar pk ek E k t → KTy ar pk ek E' (σ.kind k) t
  | _, _, .elem h => kty_leaf σ hE h (hek _ _ h)
  | _, _, .elemK h => by rw [KSub.kind_elem]; exact kty_leaf σ hE h (hel _ _ h)
  | _, _, .refine h => .refine (KTy.subst h)
  | _, _, .int => .int
  | _, _, .bool => .bool
  | _, _, .prim => by rw [KSub.kind_prim]; exact .prim
  | _, _, .sigma h => by rw [KSub.kind_tuple, ← KSub.kinds_eq]; exact .sigma (KTys.subst h)
  | _, _, .tuple h => by rw [KSub.kind_tuple, ← KSub.kinds_eq]; exact .tuple (KTys.subst h)
  | _, _, .set h => by rw [KSub.kind_set]; exact .set (KTy.subst h)
  | _, _, .map h h' => by rw [KSub.kind_map]; exact .map (KTy.subst h) (KTy.subst h')
  | _, _, .adt (ts := ts) ha hp h => by
    rw [KSub.kind_adt]
    refine .adt ha hp ?_
    have := KTys.subst h
    rwa [KSub.kinds_eq, List.map_replicate, hpk] at this
  | _, _, .app (ts := ts) ha hb h => by
    rw [KSub.kind_app]
    refine .app ha (by rw [← List.map_drop]; exact σ.bagKds hb) ?_
    have := KTys.subst h
    rw [KSub.kinds_eq] at this
    rwa [← List.map_take]
  | _, _, .bag => by rw [KSub.kind_bag]; exact .bag
  | _, _, .fn h => .fn (foK_kind_false σ h)
theorem KTys.subst : ∀ {ks : List Kind} {ts : List Ty}, KTys ar pk ek E ks ts →
    KTys ar pk ek E' (σ.kinds ks) ts
  | _, _, .nil => .nil
  | _, _, .cons h hs => .cons (KTy.subst h) (KTys.subst hs)
end
end

/-- Substitutions that fit a signature whose keys are of `KTy` keep its types of keys, where they take
the elements of `fe` that key types may hold to such elements. -/
theorem KeysK.subst {S : Sig} {ar : Id → Option Nat} {fe : Nat → Bool} (hS : KeysK S ar fe)
    {Te Te' : Nat → Ty → Prop} {σ : KSub}
    (te : ∀ i T, Te i T → Te' (σ.bag i) T)
    (bag : ∀ i T k, Te i T → BagKind S i k → BagKind S (σ.bag i) (σ.kind k))
    (hfe : ∀ i T, Te i T → fe i = true → fe (σ.bag i) = true ∧ S.foElem i = true)
    (paramKind : σ.kind S.paramKind = S.paramKind) :
    ∀ k t, S.keyTy Te k t → S.keyTy Te' (σ.kind k) t := by
  intro k t h
  have hE : ∀ i t, (Te i t ∧ fe i = true) → (Te' (σ.bag i) t ∧ fe (σ.bag i) = true) :=
    fun i t ⟨h, hf⟩ => ⟨te i t h, (hfe i t h hf).1⟩
  have hek : ∀ i t, (Te i t ∧ fe i = true) →
      σ.kind (S.elemKind i) = S.elemKind (σ.bag i) ∨ σ.kind (S.elemKind i) = .elem (σ.bag i) :=
    fun i t ⟨h, hf⟩ => ((bag i t _ h ⟨.inr rfl, (hfe i t h hf).2⟩).1).symm
  have hel : ∀ i t, (Te i t ∧ fe i = true) →
      σ.elem i = S.elemKind (σ.bag i) ∨ σ.elem i = .elem (σ.bag i) := by
    intro i t ⟨h, hf⟩
    have := (bag i t _ h ⟨.inl rfl, (hfe i t h hf).2⟩).1
    rw [KSub.kind_elem] at this
    exact this.symm
  exact (hS _ _ _).2 (KTy.subst σ paramKind hE hek hel ((hS _ _ _).1 h))

/-- `KeysK.subst` where key types may hold the first-order elements. -/
theorem KeysK.subst_fo {S : Sig} {ar : Id → Option Nat} (hS : KeysK S ar S.foElem)
    {Te Te' : Nat → Ty → Prop} {σ : KSub}
    (te : ∀ i T, Te i T → Te' (σ.bag i) T)
    (bag : ∀ i T k, Te i T → BagKind S i k → BagKind S (σ.bag i) (σ.kind k))
    (paramKind : σ.kind S.paramKind = S.paramKind) :
    ∀ k t, S.keyTy Te k t → S.keyTy Te' (σ.kind k) t :=
  hS.subst te bag (fun i T h hf => ⟨(bag i T _ h ⟨.inr rfl, hf⟩).2, hf⟩) paramKind

end Inox.Encoded
