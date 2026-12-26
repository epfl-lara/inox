/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.TypedEncoder
public import Inox.KeyKinds
import all Inox.Semantics

@[expose] public section

/-!
# The written types of map keys are of the kinds that the encoder gives them

`keyOkK K ar pk tp t` checks a written type of keys: base types, floating-point numbers of the formats
of `fp_format`, the type parameters of `tp`, tuples, sets, maps and bags of these, types of functions and
propositions, and datatypes with as many type arguments as `ar` gives their sorts, which are themselves
such types for the sorts whose kinds hold them (`K.gen`), and else closed types of the kind `pk`. Under
any substitution of the type parameters that gives those of `tp` kinds of `KTy`, the type is then of `KTy`
at the kind that the encoder gives it (`kty_kindOf`).
-/

namespace Inox.Encoded

open Inox.Semantics Inox.Bags

mutual
/-- Types without type parameters, functions, propositions or dependent tuples. -/
def closedK : Ty → Bool
  | .IntegerType | .BooleanType | .UnitType | .CharType | .RealType | .StringType | .BVType _ _
  | .FPType _ _ | .RoundingModeType => true
  | .TupleType ts | .ADTType _ ts => closedKs ts
  | .SetType t | .BagType t | .RefinementType _ t _ => closedK t
  | .MapType k v => closedK k && closedK v
  | _ => false
def closedKs : List Ty → Bool
  | [] => true
  | t :: ts => closedK t && closedKs ts
end

mutual
theorem erase_subst_closedK (sub : List Param) : ∀ {t : Ty}, closedK t = true →
    erase (subst_type sub t) = erase t
  | .IntegerType, _ | .BooleanType, _ | .UnitType, _ | .CharType, _ | .RealType, _
  | .StringType, _ | .BVType _ _, _ | .FPType _ _, _ | .RoundingModeType, _ => by
    simp only [subst_type]
  | .TupleType ts, h => by
    simp only [closedK] at h; simp only [subst_type, erase, erase_subst_closedKs sub h]
  | .ADTType _ ts, h => by
    simp only [closedK] at h; simp only [subst_type, erase, erase_subst_closedKs sub h]
  | .SetType t, h => by
    simp only [closedK] at h; simp only [subst_type, erase, erase_subst_closedK sub h]
  | .BagType t, h => by
    simp only [closedK] at h; simp only [subst_type, erase, erase_subst_closedK sub h]
  | .RefinementType _ t _, h => by
    simp only [closedK] at h; simp only [subst_type, erase, erase_subst_closedK sub h]
  | .MapType k v, h => by
    simp only [closedK, Bool.and_eq_true] at h
    simp only [subst_type, erase, erase_subst_closedK sub h.1, erase_subst_closedK sub h.2]
  | .TypeParameter _, h | .FunctionType _ _, h | .PiType _ _, h | .SigmaType _ _, h
  | .PropType, h => by simp [closedK] at h
theorem erase_subst_closedKs (sub : List Param) : ∀ {ts : List Ty}, closedKs ts = true →
    erase_all (subst_types sub ts) = erase_all ts
  | [], _ => by simp only [subst_types]
  | t :: ts, h => by
    simp only [closedKs, Bool.and_eq_true] at h
    simp only [subst_types, erase_all, erase_subst_closedK sub h.1, erase_subst_closedKs sub h.2]
end

mutual
/-- The written types of keys whose kinds are of `KTy` at their types (`kty_kindOf`). -/
def keyOkK (K : EncCfg) (ar : Id → Option Nat) (pk : Kind) (tp : Id → Bool) : Ty → Bool
  | .IntegerType | .BooleanType | .UnitType | .CharType | .RealType | .StringType | .BVType _ _
  | .RoundingModeType | .BagType _ | .FunctionType _ _ | .PiType _ _ | .PropType | .FPType _ _ => true
  | .TypeParameter a => tp a
  | .TupleType ts => keyOkKs K ar pk tp ts
  | .SetType t | .RefinementType _ t _ => keyOkK K ar pk tp t
  | .MapType k v => keyOkK K ar pk tp k && keyOkK K ar pk tp v
  | .ADTType s ts => ar s == some ts.length &&
      (if K.gen s then keyOkKs K ar pk tp ts else ts.isEmpty || (foK pk && keyArgsK K ar pk tp ts))
  | .SigmaType ps t => keyOkKP K ar pk tp ps && keyOkK K ar pk tp t
def keyOkKs (K : EncCfg) (ar : Id → Option Nat) (pk : Kind) (tp : Id → Bool) : List Ty → Bool
  | [] => true
  | t :: ts => keyOkK K ar pk tp t && keyOkKs K ar pk tp ts
/-- `keyOkKs` at the types of parameters. -/
def keyOkKP (K : EncCfg) (ar : Id → Option Nat) (pk : Kind) (tp : Id → Bool) : List Param → Bool
  | [] => true
  | .Param _ t :: ps => keyOkK K ar pk tp t && keyOkKP K ar pk tp ps
/-- The type arguments of a sort whose kind doesn't hold them: closed types of the kind `pk`. -/
def keyArgsK (K : EncCfg) (ar : Id → Option Nat) (pk : Kind) (tp : Id → Bool) : List Ty → Bool
  | [] => true
  | t :: ts => closedK t && kindEq (kindOf K (erase t)) pk && keyOkK K ar pk tp t &&
      keyArgsK K ar pk tp ts
end

private theorem len_erase_all' : ∀ ts : List Ty, (erase_all ts).length = ts.length
  | [] => rfl
  | _ :: ts => by simp [erase_all, len_erase_all' ts]

private theorem len_subst_types (sub : List Param) : ∀ ts : List Ty, (subst_types sub ts).length = ts.length
  | [] => by simp [subst_types]
  | _ :: ts => by simp [subst_types, len_subst_types sub ts]

private theorem len_kindsOf (K : EncCfg) : ∀ ts : List Ty, (kindsOf K ts).length = ts.length
  | [] => rfl
  | _ :: ts => by simp [kindsOf, len_kindsOf K ts]

section
variable (K : EncCfg) {ar : Id → Option Nat} {pk : Kind} {tp : Id → Bool} {ek : Nat → Kind}
  {E : Nat → Ty → Prop} (sub : List Param)
  (htp : ∀ a, tp a = true →
    KTy ar pk ek E (kindOf K (erase (subst_type sub (.TypeParameter a)))) (.TypeParameter a))
  (hin : ∀ s ts, (K.inner s ts).all bagKd = true)
include htp hin

set_option linter.unusedSectionVars false in
mutual
/-- The written types of keys of `keyOkK` are of `KTy` at the kinds that the encoder gives them, under
substitutions that give the type parameters of `tp` such kinds. -/
theorem kty_kindOf : ∀ {t : Ty}, keyOkK K ar pk tp t = true →
    KTy ar pk ek E (kindOf K (erase (subst_type sub t))) t
  | .IntegerType, _ => by simp only [subst_type, erase, kindOf]; exact .int
  | .BooleanType, _ => by simp only [subst_type, erase, kindOf]; exact .bool
  | .UnitType, _ => by simp only [subst_type, erase, kindOf]; exact .prim (c := .unit)
  | .CharType, _ => by simp only [subst_type, erase, kindOf]; exact .prim (c := .char)
  | .RealType, _ => by simp only [subst_type, erase, kindOf]; exact .prim (c := .real)
  | .StringType, _ => by simp only [subst_type, erase, kindOf]; exact .prim (c := .string)
  | .BVType sg w, _ => by simp only [subst_type, erase, kindOf]; exact .prim (c := .bv sg w)
  | .RoundingModeType, _ => by simp only [subst_type, erase, kindOf]; exact .prim (c := .rm)
  | .FPType e s, _ => by simp only [subst_type, erase, kindOf]; exact .prim (c := .fp e s)
  | .TypeParameter a, h => htp a h
  | .BagType _, _ => by simp only [subst_type, erase, kindOf]; exact .bag
  | .FunctionType _ _, _ => .fn (by simp [subst_type, erase, kindOf, foKind])
  | .PiType _ _, _ => .fn (by simp [subst_type, erase, kindOf, foKind])
  | .PropType, _ => .fn (by simp [subst_type, erase, kindOf, foKind])
  | .SigmaType ps t, h => by
    simp only [keyOkK, Bool.and_eq_true] at h
    simp only [subst_type, erase, kindOf]; exact .sigma (kty_kindsOfP h.1 h.2)
  | .RefinementType _ t _, h => by
    simp only [keyOkK] at h
    simp only [subst_type]; exact .refine (kty_kindOf h)
  | .TupleType ts, h => by
    simp only [keyOkK] at h
    simp only [subst_type, erase, kindOf]; exact .tuple (kty_kindsOf h)
  | .SetType t, h => by
    simp only [keyOkK] at h
    simp only [subst_type, erase, kindOf]; exact .set (kty_kindOf h)
  | .MapType k v, h => by
    simp only [keyOkK, Bool.and_eq_true] at h
    simp only [subst_type, erase, kindOf]; exact .map (kty_kindOf h.1) (kty_kindOf h.2)
  | .ADTType s ts, h => by
    simp only [keyOkK, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨ha, h⟩ := h
    simp only [subst_type, erase, kindOf]
    by_cases hg : K.gen s
    · simp only [hg, ↓reduceIte] at h ⊢
      refine .app ha ?_ ?_
      · have hl : (kindsOf K (erase_all (subst_types sub ts))).length = ts.length := by
          rw [len_kindsOf, len_erase_all', len_subst_types]
        rw [← hl, List.drop_left]; exact hin _ _
      have hl : (kindsOf K (erase_all (subst_types sub ts))).length = ts.length := by
        rw [len_kindsOf, len_erase_all', len_subst_types]
      rw [← hl, List.take_left]
      exact kty_kindsOf h
    · simp only [hg, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true, List.isEmpty_iff,
        Bool.and_eq_true] at h ⊢
      refine .adt ha (h.imp id (·.1)) ?_
      rcases h with rfl | ⟨_, h⟩
      · exact .nil
      · exact kty_args h
termination_by t _ => sizeOf t
theorem kty_kindsOf : ∀ {ts : List Ty}, keyOkKs K ar pk tp ts = true →
    KTys ar pk ek E (kindsOf K (erase_all (subst_types sub ts))) ts
  | [], _ => by simp only [subst_types, erase_all, kindsOf]; exact .nil
  | t :: ts, h => by
    simp only [keyOkKs, Bool.and_eq_true] at h
    simp only [subst_types, erase_all, kindsOf]
    exact .cons (kty_kindOf h.1) (kty_kindsOf h.2)
termination_by ts _ => sizeOf ts
theorem kty_args : ∀ {ts : List Ty}, keyArgsK K ar pk tp ts = true →
    KTys ar pk ek E (List.replicate ts.length pk) ts
  | [], _ => .nil
  | t :: ts, h => by
    simp only [keyArgsK, Bool.and_eq_true] at h
    obtain ⟨⟨⟨hc, hk⟩, ht⟩, hs⟩ := h
    have := kty_kindOf ht
    rw [erase_subst_closedK sub hc, kindEq_eq hk] at this
    exact .cons this (kty_args hs)
termination_by ts _ => sizeOf ts
theorem kty_kindsOfP : ∀ {ps : List Param} {t : Ty}, keyOkKP K ar pk tp ps = true → keyOkK K ar pk tp t = true →
    KTys ar pk ek E (kindsOf K (erase_all (append_types (subst_params sub ps) [subst_type sub t])))
      (param_types ps ++ [t])
  | [], _, _, ht => by
    simp only [subst_params, append_types, erase_all, kindsOf, param_types, List.nil_append]
    exact .cons (kty_kindOf ht) .nil
  | .Param _ u :: ps, _, h, ht => by
    simp only [keyOkKP, Bool.and_eq_true] at h
    simp only [subst_params, append_types, erase_all, kindsOf, param_types, List.cons_append]
    exact .cons (kty_kindOf h.1) (kty_kindsOfP h.2 ht)
termination_by ps t _ _ => sizeOf ps + sizeOf t
end
end

private theorem erase_all_params_snoc : ∀ (ps : List Param) (t : Ty),
    append_types (erase_params ps) [erase t] = erase_all (param_types ps ++ [t])
  | [], _ => rfl
  | .Param _ u :: ps, t => by
    simp only [erase_params, append_types, param_types, List.cons_append, erase_all,
      erase_all_params_snoc ps t]

section
variable (K : EncCfg) {ar : Id → Option Nat} {pk : Kind} {tp : Id → Bool} {T : Nat → Ty}
  (hK : ∀ a, K.tparam a = .other a) (hin : ∀ s ts, (K.inner s ts).all bagKd = true)
include hK hin

set_option linter.unusedSectionVars false in
mutual
/-- The erasures of the written types of keys of `keyOkK`, at first-order kinds, are of `KTyF` at the
kinds that the encoder gives them, where it gives type parameters their own kinds. -/
theorem ktyF_kindOf : ∀ {t : Ty}, keyOkK K ar pk tp t = true → foK (kindOf K (erase t)) = true →
    KTyF ar pk T (kindOf K (erase t)) (erase t)
  | .IntegerType, _, _ => .int
  | .BooleanType, _, _ => .bool
  | .UnitType, _, _ => .prim (c := .unit)
  | .CharType, _, _ => .prim (c := .char)
  | .RealType, _, _ => .prim (c := .real)
  | .StringType, _, _ => .prim (c := .string)
  | .BVType sg w, _, _ => .prim (c := .bv sg w)
  | .FPType e s, _, _ => .prim (c := .fp e s)
  | .RoundingModeType, _, _ => .prim (c := .rm)
  | .TypeParameter a, _, _ => by simp only [erase, kindOf]; rw [hK]; exact .tparam a
  | .BagType _, _, _ => by simp only [erase, kindOf]; exact .bag rfl
  | .FunctionType _ _, _, hf | .PiType _ _, _, hf | .PropType, _, hf => by
    simp [erase, kindOf, foKind] at hf
  | .SigmaType ps t, h, hf => by
    simp only [keyOkK, Bool.and_eq_true] at h
    simp only [erase, kindOf, foKind] at hf ⊢
    rw [erase_all_params_snoc] at hf ⊢
    exact .tuple (ktysF_kindOfP h.1 h.2 hf)
  | .RefinementType _ t _, h, hf => by
    simp only [keyOkK] at h; simp only [erase] at hf ⊢; exact ktyF_kindOf h hf
  | .TupleType ts, h, hf => by
    simp only [keyOkK] at h; simp only [erase, kindOf, foKind] at hf ⊢; exact .tuple (ktysF_kindsOf h hf)
  | .SetType t, h, hf => by
    simp only [keyOkK] at h; simp only [erase, kindOf, foKind] at hf ⊢; exact .set (ktyF_kindOf h hf)
  | .MapType k v, h, hf => by
    simp only [keyOkK, Bool.and_eq_true] at h
    simp only [erase, kindOf, foKind, Bool.and_eq_true] at hf ⊢
    exact .map (ktyF_kindOf h.1 hf.1) (ktyF_kindOf h.2 hf.2)
  | .ADTType s ts, h, hf => by
    simp only [keyOkK, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨ha, h⟩ := h
    have hl : (erase_all ts).length = ts.length := len_erase_all' ts
    simp only [erase, kindOf] at hf ⊢
    by_cases hg : K.gen s
    · simp only [hg, ↓reduceIte] at h hf ⊢
      simp only [foKind, Bool.true_and] at hf
      have hk : (kindsOf K (erase_all ts)).length = (erase_all ts).length := len_kindsOf K _
      refine .app (by rw [hl]; exact ha) hf (by rw [← hk, List.drop_left]; exact hin _ _) ?_
      rw [← hk, List.take_left]
      have hf' := foKs_take (kindsOf K (erase_all ts)).length hf
      rw [List.take_left] at hf'
      exact ktysF_kindsOf h hf'
    · simp only [hg, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true, List.isEmpty_iff,
        Bool.and_eq_true] at h ⊢
      refine .adt (by rw [hl]; exact ha) ?_
      rw [hl]
      rcases h with rfl | ⟨hp, h⟩
      · exact .nil
      · exact ktysF_args hp h
termination_by t _ _ => sizeOf t
theorem ktysF_kindsOf : ∀ {ts : List Ty}, keyOkKs K ar pk tp ts = true → foKs (kindsOf K (erase_all ts)) = true →
    KTysF ar pk T (kindsOf K (erase_all ts)) (erase_all ts)
  | [], _, _ => .nil
  | t :: ts, h, hf => by
    simp only [keyOkKs, Bool.and_eq_true] at h
    simp only [erase_all, kindsOf, foKinds, Bool.and_eq_true] at hf ⊢
    exact .cons (ktyF_kindOf h.1 hf.1) (ktysF_kindsOf h.2 hf.2)
termination_by ts _ _ => sizeOf ts
theorem ktysF_args (hp : foK pk = true) : ∀ {ts : List Ty}, keyArgsK K ar pk tp ts = true →
    KTysF ar pk T (List.replicate ts.length pk) (erase_all ts)
  | [], _ => .nil
  | t :: ts, h => by
    simp only [keyArgsK, Bool.and_eq_true] at h
    obtain ⟨⟨⟨_, hk⟩, ht⟩, hs⟩ := h
    have hk := kindEq_eq hk
    have := ktyF_kindOf ht (by rw [hk]; exact hp)
    rw [hk] at this
    exact .cons this (ktysF_args hp hs)
termination_by ts _ => sizeOf ts
theorem ktysF_kindOfP : ∀ {ps : List Param} {t : Ty}, keyOkKP K ar pk tp ps = true → keyOkK K ar pk tp t = true →
    foKs (kindsOf K (erase_all (param_types ps ++ [t]))) = true →
    KTysF ar pk T (kindsOf K (erase_all (param_types ps ++ [t]))) (erase_all (param_types ps ++ [t]))
  | [], _, _, ht, hf => by
    simp only [param_types, List.nil_append, erase_all, kindsOf, foKinds, Bool.and_eq_true] at hf ⊢
    exact .cons (ktyF_kindOf ht hf.1) .nil
  | .Param _ u :: ps, _, h, ht, hf => by
    simp only [keyOkKP, Bool.and_eq_true] at h
    simp only [param_types, List.cons_append, erase_all, kindsOf, foKinds, Bool.and_eq_true] at hf ⊢
    exact .cons (ktyF_kindOf h.1 hf.1) (ktysF_kindOfP h.2 ht hf.2)
termination_by ps t _ _ _ => sizeOf ps + sizeOf t
end
end

end Inox.Encoded
