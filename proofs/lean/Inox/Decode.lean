/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.EncodedBack
import all Inox.Semantics

@[expose] public section

namespace Inox.Encoded
open Inox.Semantics Inox.Bags Inox.Typing

section Inj
variable {N : Names} {S : Sig} {Te : Nat → Ty → Prop} {Γ : Id → Option Kind}

theorem encTy_inj {N : Names} {t t' : Ty} (h : noBag N t = true) (h' : noBag N t' = true)
    (e : encTy N t = encTy N t') : t = t' := by
  rw [← dec_enc N t h, e, dec_enc N t' h']

theorem encTys_inj {N : Names} {ts ts' : List Ty} (h : noBags N ts = true) (h' : noBags N ts' = true)
    (e : encTys N ts = encTys N ts') : ts = ts' := by
  have := encTy_inj (N := N) (t := .TupleType ts) (t' := .TupleType ts') (by simpa only [noBag] using h)
    (by simpa only [noBag] using h') (by simp only [encTy, e])
  simpa only [Ty.TupleType.injEq] using this

mutual
theorem encTys_self {N : Names} : ∀ {ts : List Ty}, (∀ t ∈ ts, encTy N t = t) → encTys N ts = ts
  | [], _ => by simp only [encTys]
  | t :: ts, h => by
    simp only [encTys, h t List.mem_cons_self,
      encTys_self fun u hu => h u (List.mem_cons_of_mem _ hu)]
theorem noBags_of {N : Names} : ∀ {ts : List Ty}, (∀ t ∈ ts, noBag N t = true) → noBags N ts = true
  | [], _ => by simp only [noBags]
  | t :: ts, h => by
    simp only [noBags, h t List.mem_cons_self,
      noBags_of fun u hu => h u (List.mem_cons_of_mem _ hu), Bool.and_self]
end

theorem enc_baseTy {N : Names} {t : Ty}
    (h : noBag N (baseTy t) = true ∧ encTy N (baseTy t) = baseTy t) :
    noBag N t = true ∧ encTy N t = t := by
  cases t <;> first | exact h | (simp only [baseTy] at h; simp only [noBag, encTy, h, and_self])

theorem enc_params {N : Names} : ∀ {ps : List Param}, (∀ p ∈ ps, noBag N (paramTy p) = true ∧
    encTy N (paramTy p) = paramTy p) → noBagPs N ps = true ∧ encParams N ps = ps
  | [], _ => by simp only [noBagPs, encParams, and_self]
  | .Param x t :: ps, h => by
    have h1 := h _ List.mem_cons_self
    have h2 := enc_params fun p hp => h p (List.mem_cons_of_mem _ hp)
    simp only [paramTy] at h1
    simp only [noBagPs, encParams, h1, h2, Bool.and_self, and_self]

/-- The encoder keeps the types without bags. -/
theorem pureTy_enc {D : Sorts} {ok : Ty → Prop} {R : Id → Expr → Prop} (hw : D N.wbag = none)
    {B : List Id} {t : Ty} (h : PureTy D ok R B t) : noBag N t = true ∧ encTy N t = t := by
  induction h with
  | int | bool | tparam _ => simp [noBag, encTy]
  | prim h => cases h <;> simp [noBag, encTy]
  | tuple _ ih =>
    simp only [noBag, encTy, noBags_of fun t h => (ih t h).1, encTys_self fun t h => (ih t h).2,
      and_self]
  | set _ _ ih => simp only [noBag, encTy, ih, and_self]
  | @adt s args tps ctors hs _ _ _ ih =>
    have hne : s ≠ N.wbag := fun e => by rw [e, hw] at hs; cases hs
    simp only [noBag, encTy, noBags_of fun t h => (ih t h).1, encTys_self fun t h => (ih t h).2,
      Bool.and_true, bne_iff_ne, ne_eq, hne, not_false_eq_true, and_self]
  | refine _ _ _ ih => simp only [noBag, encTy, ih, and_self]
  | sigma _ _ _ ihps ihu =>
    simp only [noBag, encTy, enc_params fun p hp => enc_baseTy (ihps p hp), enc_baseTy ihu,
      Bool.and_self, and_self]
  | map _ _ _ _ _ ih1 ih2 => simp only [noBag, encTy, ih1, ih2, Bool.and_self, and_self]

/-- No predicate refines a type of parameters on values that hold bags. -/
def _root_.Inox.Encoded.Sig.Unrefined (S : Sig) : Prop := ∀ Te Γ k x p p', ¬ S.refine Te Γ k x p p'

/-- The encoder makes of the type of a parameter of a quantifier what it makes of types. -/
theorem paramKind_enc (hw : S.sorts N.wbag = none) (hr : S.Unrefined) {t t' : Ty} {k : Kind}
    (h : ParamKind S N Te t t' k) : noBag N t = true ∧ encTy N t = t' := by
  induction h with
  | elem _ _ _ hT hn => exact ⟨hn, hT.symm⟩
  | pure h => exact pureTy_enc hw h
  | inst h => exact pureTy_enc hw (inst_pure h)
  | bag _ _ _ _ _ _ ih | set _ _ _ _ _ ih => simp only [noBag, encTy, ih, and_self]
  | map _ _ _ _ _ _ _ _ _ _ ih1 ih2 => simp only [noBag, encTy, ih1, ih2, Bool.and_self, and_self]
  | tupleNil => simp only [noBag, noBags, encTy, encTys, and_self]
  | tupleCons _ _ ih1 ih2 =>
    simp only [noBag, encTy, Ty.TupleType.injEq] at ih2
    simp only [noBag, noBags, encTy, encTys, ih1, ih2, Bool.and_self, and_self]
  | refine _ hp => exact absurd hp (hr _ _ _ _ _ _)

/-- The hypothesis of the induction in `encodes_inj`, for a part of the term. -/
theorem use_ih {a a' a2 : Expr} {u u2 : Bool} {Γ2 : Id → Option Kind}
    (ih : u = true → ∀ (Γ2 : Id → Option Kind) (e2 e'' : Expr) (u2 : Bool),
      (∃ cl2 k2, Encodes N S Te cl2 Γ2 e2 e'' k2 u2) → e'' = a' → u2 = true → a = e2)
    (hu : u = true) (hu2 : u2 = true) (h : ∃ cl2 k2, Encodes N S Te cl2 Γ2 a2 a' k2 u2) :
    a = a2 := ih hu _ _ _ _ h rfl hu2

/-- The entries of a literal of a map whose keys and values come from encoded tuples of the same
kinds are none only where there are no keys and no values. -/
theorem zip_nil {ks ks' vs vs' : List Expr} {n : Nat} {k1 k2 : Kind}
    (hk : ks.length = (List.replicate n k1).length ∧ ks'.length = (List.replicate n k1).length)
    (hv : vs.length = (List.replicate n k2).length ∧ vs'.length = (List.replicate n k2).length)
    (h : List.zipWith ExprPair.ExprPair ks' vs' = []) : ks = [] ∧ vs = [] := by
  simp only [List.length_replicate] at hk hv
  rcases ks' with _ | ⟨_, _⟩ <;> rcases vs' with _ | ⟨_, _⟩ <;>
    simp_all [List.zipWith, ← List.length_eq_zero_iff]

/-- The keys and values of literals of maps of the same entries are the same, where both have
as many keys as values. -/
theorem zip_inj {ks ks' vs vs' ks2 ks2' vs2 vs2' : List Expr} {n n2 : Nat} {k1 k2 k3 k4 : Kind}
    (hk : ks2.length = (List.replicate n2 k1).length ∧ ks2'.length = (List.replicate n2 k1).length)
    (hv : vs2.length = (List.replicate n2 k2).length ∧ vs2'.length = (List.replicate n2 k2).length)
    (hk' : ks.length = (List.replicate n k3).length ∧ ks'.length = (List.replicate n k3).length)
    (hv' : vs.length = (List.replicate n k4).length ∧ vs'.length = (List.replicate n k4).length)
    (h : List.zipWith ExprPair.ExprPair ks' vs' = List.zipWith ExprPair.ExprPair ks2' vs2') :
    ks' = ks2' ∧ vs' = vs2' := by
  simp only [List.length_replicate] at hk hv hk' hv'
  have l1 : ks'.length = vs'.length := by omega
  have l2 : ks2'.length = vs2'.length := by omega
  clear hk hv hk' hv'
  induction ks' generalizing vs' ks2' vs2' with
  | nil =>
    rcases vs' with _ | _ <;> simp at l1
    rcases ks2' with _ | ⟨_, _⟩ <;> rcases vs2' with _ | ⟨_, _⟩ <;> simp_all [List.zipWith]
  | cons a as ih =>
    rcases vs' with _ | ⟨b, bs⟩ <;> simp at l1
    rcases ks2' with _ | ⟨a2, as2⟩
    · simp [List.zipWith] at h
    rcases vs2' with _ | ⟨b2, bs2⟩
    · simp at l2
    simp only [List.zipWith, List.cons.injEq, ExprPair.ExprPair.injEq] at h ⊢
    obtain ⟨⟨rfl, rfl⟩, hr⟩ := h
    obtain ⟨rfl, rfl⟩ := ih hr (by simpa using l1) (by simpa using l2)
    exact ⟨⟨rfl, rfl⟩, rfl, rfl⟩

/-- What an encoding of a literal of a set is of. -/
theorem set_inv {cl : Bool} {Γ2 : Id → Option Kind} {e2 e'' : Expr} {k : Kind} {u : Bool}
    {es' : List Expr} {t' : Ty} (h : Encodes N S Te cl Γ2 e2 e'' k u) (hE : e'' = .FiniteSet es' t') :
    ∃ es2 t2, e2 = .FiniteSet es2 t2 ∧ noBag N t2 = true ∧ encTy N t2 = t' ∧
      ∃ cl2 ks, Encodes N S Te cl2 Γ2 (.Tuple es2) (.Tuple es') (.tuple ks) u := by
  cases h <;> (try (cases hE; done))
  case setEmpty =>
    simp only [Expr.FiniteSet.injEq] at hE
    obtain ⟨rfl, rfl⟩ := hE
    exact ⟨[], _, rfl, ‹_›, rfl, cl, [], .tupleNil⟩
  case setLit =>
    simp only [Expr.FiniteSet.injEq] at hE
    obtain ⟨rfl, rfl⟩ := hE
    exact ⟨_, _, rfl, ‹_›, rfl, cl, _, ‹_›⟩
  case primOp => subst hE; cases ‹Inox.Prim.PrimOp _ _ _ _ _ _›

/-- What an encoding of a literal of a map is of. -/
theorem map_inv {cl : Bool} {Γ2 : Id → Option Kind} {e2 e'' : Expr} {k : Kind} {u : Bool}
    {ps' : List ExprPair} {d' : Expr} {kt' vt' : Ty} (h : Encodes N S Te cl Γ2 e2 e'' k u)
    (hE : e'' = .FiniteMap ps' d' kt' vt') :
    ∃ ks2 vs2 ks2' vs2' d2 kt2 vt2 n kk kv,
      e2 = .FiniteMap (List.zipWith ExprPair.ExprPair ks2 vs2) d2 kt2 vt2 ∧
      ps' = List.zipWith ExprPair.ExprPair ks2' vs2' ∧ noBag N kt2 = true ∧ noBag N vt2 = true ∧
      encTy N kt2 = kt' ∧ encTy N vt2 = vt' ∧
      (∃ cl2, Encodes N S Te cl2 Γ2 (.Tuple ks2) (.Tuple ks2') (.tuple (List.replicate n kk)) u) ∧
      (∃ cl2, Encodes N S Te cl2 Γ2 (.Tuple vs2) (.Tuple vs2') (.tuple (List.replicate n kv)) u) ∧
      ∃ cl2 k2, Encodes N S Te cl2 Γ2 d2 d' k2 u := by
  cases h <;> (try (cases hE; done))
  case mapEmpty =>
    simp only [Expr.FiniteMap.injEq] at hE
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hE
    exact ⟨[], [], [], [], _, _, _, 0, .int, .int, rfl, rfl, ‹_›, ‹_›, rfl, rfl, ⟨cl, .tupleNil⟩,
      ⟨cl, .tupleNil⟩, cl, _, ‹_›⟩
  case mapLit =>
    simp only [Expr.FiniteMap.injEq] at hE
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hE
    rename_i hks hvs hd
    exact ⟨_, _, _, _, _, _, _, _, _, _, rfl, rfl, ‹_›, ‹_›, rfl, rfl, ⟨cl, hks⟩, ⟨cl, hvs⟩, cl, _,
      hd⟩
  case primOp => subst hE; cases ‹Inox.Prim.PrimOp _ _ _ _ _ _›

end Inj

end Inox.Encoded
