/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.EncodesMove
public import Inox.TypedEncoder
import all Inox.Semantics

@[expose] public section


/-! # Encodings at other elements

The body of a function with type parameters is encoded once, with elements of bags for the types
that mention its type parameters. At type arguments, the same body is the encoding of the same
expression where these elements are others, those of the types that the type arguments make of
them, and the values of these elements have the kinds of their types there.

`Encodes.subst`: an encoding at the types of elements `Te` is one at `Te'`, where the elements `i`
are the elements `σ.bag i`, the values of the elements `i` are of the kinds `σ.elem i` and those
of the other type parameters `a` of the kinds `σ.other a` (`KSub.kind`), wherever the signature
keeps the substitution (`KSub.Fits`): its functions at the elements `is` are at `is.map σ.bag` of
the kinds that `σ` makes of theirs, and it keeps the kinds of the fields of its sorts.
-/

namespace Inox.Encoded

open Inox.Semantics Inox.Bags Inox.Typing

/-- A substitution of the elements of bags in kinds: the elements `i` become the elements
`bag i`, the values of the elements `i` are of the kind `elem i`, and those of the type parameter
`a` that isn't of elements of the kind `other a`. -/
structure KSub where
  elem : Nat → Kind
  bag : Nat → Nat
  other : Id → Kind

mutual
/-- The kind that a substitution makes of a kind. -/
def KSub.kind (σ : KSub) : Kind → Kind
  | .elem i => σ.elem i
  | .bag i => .bag (σ.bag i)
  | .other a => σ.other a
  | .tuple ks => .tuple (σ.kinds ks)
  | .fn ks k => .fn (σ.kinds ks) (σ.kind k)
  | .set k => .set (σ.kind k)
  | .app s ks => .app s (σ.kinds ks)
  | .map k v => .map (σ.kind k) (σ.kind v)
  | .int => .int
  | .bool => .bool
  | .adt s => .adt s
  | .prim c => .prim c
  | .param i => .param i
  | .prop => .prop
def KSub.kinds (σ : KSub) : List Kind → List Kind
  | [] => []
  | k :: ks => σ.kind k :: σ.kinds ks
end

namespace KSub

variable (σ : KSub)

theorem kinds_eq : ∀ ks : List Kind, σ.kinds ks = ks.map σ.kind
  | [] => rfl
  | k :: ks => by simp only [kinds, List.map_cons, kinds_eq ks]

@[simp] theorem kind_tuple (ks : List Kind) : σ.kind (.tuple ks) = .tuple (ks.map σ.kind) := by
  simp only [kind, kinds_eq]
@[simp] theorem kind_fn (ks : List Kind) (k : Kind) :
    σ.kind (.fn ks k) = .fn (ks.map σ.kind) (σ.kind k) := by
  simp only [kind, kinds_eq]
@[simp] theorem kind_app (s : Id) (ks : List Kind) : σ.kind (.app s ks) = .app s (ks.map σ.kind) := by
  simp only [kind, kinds_eq]
@[simp] theorem kind_set (k : Kind) : σ.kind (.set k) = .set (σ.kind k) := by simp only [kind]
@[simp] theorem kind_map (k v : Kind) : σ.kind (.map k v) = .map (σ.kind k) (σ.kind v) := by
  simp only [kind]
@[simp] theorem kind_bag (i : Nat) : σ.kind (.bag i) = .bag (σ.bag i) := by simp only [kind]
@[simp] theorem kind_elem (i : Nat) : σ.kind (.elem i) = σ.elem i := by simp only [kind]
@[simp] theorem kind_other (a : Id) : σ.kind (.other a) = σ.other a := by simp only [kind]
@[simp] theorem kind_int : σ.kind .int = .int := by simp only [kind]
@[simp] theorem kind_bool : σ.kind .bool = .bool := by simp only [kind]
@[simp] theorem kind_prop : σ.kind .prop = .prop := by simp only [kind]
@[simp] theorem kind_adt (s : Id) : σ.kind (.adt s) = .adt s := by simp only [kind]
@[simp] theorem kind_prim (c : Inox.Prim.PrimC) : σ.kind (.prim c) = .prim c := by simp only [kind]
@[simp] theorem kind_param (i : Nat) : σ.kind (.param i) = .param i := by simp only [kind]

theorem kind_primKind (k : Inox.Prim.PrimK) : σ.kind (primKind k) = primKind k := by
  cases k <;> simp [primKind]

theorem nthKind_map : ∀ (ks : List Kind) (i : Int) {k : Kind}, nthKind ks i = some k →
    nthKind (ks.map σ.kind) i = some (σ.kind k)
  | [], _, _, h => by simp [nthKind] at h
  | k :: ks, i, k', h => by
    simp only [nthKind] at h
    simp only [List.map_cons, nthKind]
    split at h
    · cases h; simp_all
    · simp only [‹¬_›, ↓reduceIte]; exact nthKind_map ks (i - 1) h

/-- The kinds of the elements and of the type parameters that a substitution gives don't mention the
type parameters of sorts. -/
def Closed : Prop := (∀ ks i, substKind ks (σ.elem i) = σ.elem i) ∧ ∀ ks a, substKind ks (σ.other a) = σ.other a

mutual
theorem kind_substKind (hc : σ.Closed) (ks : List Kind) :
    ∀ k : Kind, σ.kind (substKind ks k) = substKind (ks.map σ.kind) (σ.kind k)
  | .param i => by
    simp only [substKind, kind_param, List.getElem?_map]
    cases ks[i]? <;> simp
  | .elem i => by simp only [substKind, kind_elem, hc.1]
  | .other a => by simp only [substKind, kind_other, hc.2]
  | .bag i => by simp only [substKind, kind_bag]
  | .int | .bool | .prop | .adt _ | .prim _ => by simp only [substKind, kind]
  | .tuple ls => by
    simp only [substKind, kind_tuple, Kind.tuple.injEq]; exact kinds_substKinds hc ks ls
  | .fn ls l => by
    simp only [substKind, kind_fn, Kind.fn.injEq]
    exact ⟨kinds_substKinds hc ks ls, kind_substKind hc ks l⟩
  | .set l => by simp only [substKind, kind_set, Kind.set.injEq]; exact kind_substKind hc ks l
  | .app s ls => by
    simp only [substKind, kind_app, Kind.app.injEq, true_and]; exact kinds_substKinds hc ks ls
  | .map k v => by
    simp only [substKind, kind_map, Kind.map.injEq]
    exact ⟨kind_substKind hc ks k, kind_substKind hc ks v⟩
theorem kinds_substKinds (hc : σ.Closed) (ks : List Kind) :
    ∀ ls : List Kind, (substKinds ks ls).map σ.kind = substKinds (ks.map σ.kind) (ls.map σ.kind)
  | [] => rfl
  | l :: ls => by
    simp only [substKinds, List.map_cons, List.cons.injEq]
    exact ⟨kind_substKind hc ks l, kinds_substKinds hc ks ls⟩
end

/-- The fields of a sort whose kinds the substitution keeps, at the kinds of type arguments that it
makes of `ks`. -/
theorem substFields_map (hc : σ.Closed) (ks : List Kind) (fs : List (Id × Kind))
    (hf : ∀ p ∈ fs, σ.kind p.2 = p.2) :
    ((substFields ks fs).map Prod.snd).map σ.kind = (substFields (ks.map σ.kind) fs).map Prod.snd := by
  induction fs with
  | nil => rfl
  | cons p fs ih =>
    simp only [substFields, List.map_cons, List.map_map, List.cons.injEq] at ih ⊢
    refine ⟨?_, ih fun q hq => hf q (List.mem_cons_of_mem _ hq)⟩
    rw [kind_substKind σ hc, hf p List.mem_cons_self]

mutual
theorem kind_pureKind (κ : Kind) : ∀ t : Ty, σ.kind (pureKind κ t) = pureKind (σ.kind κ) t
  | .IntegerType | .BooleanType | .UnitType | .CharType | .RealType | .StringType | .BVType _ _
  | .FPType _ _ | .RoundingModeType | .ADTType _ _ => by simp [pureKind]
  | .TypeParameter _ | .BagType _ | .FunctionType _ _ | .PropType | .PiType _ _ => by
    simp only [pureKind]
  | .RefinementType _ t _ => by simp only [pureKind]; exact kind_pureKind κ t
  | .MapType k v => by simp only [pureKind, kind_map, kind_pureKind κ k, kind_pureKind κ v]
  | .SetType t => by simp only [pureKind, kind_set, kind_pureKind κ t]
  | .TupleType ts => by simp only [pureKind, kind_tuple, kinds_pureKinds κ ts]
  | .SigmaType ps u => by
    simp only [pureKind, kind_tuple, List.map_append, kinds_pureKindsP κ ps, List.map_cons,
      List.map_nil, kind_pureKind κ u]
theorem kinds_pureKinds (κ : Kind) : ∀ ts : List Ty, (pureKinds κ ts).map σ.kind = pureKinds (σ.kind κ) ts
  | [] => rfl
  | t :: ts => by simp only [pureKinds, List.map_cons, kind_pureKind κ t, kinds_pureKinds κ ts]
theorem kinds_pureKindsP (κ : Kind) :
    ∀ ps : List Param, (pureKindsP κ ps).map σ.kind = pureKindsP (σ.kind κ) ps
  | [] => rfl
  | .Param _ t :: ps => by simp only [pureKindsP, List.map_cons, kind_pureKind κ t, kinds_pureKindsP κ ps]
end

theorem kind_replicate (n : Nat) (k : Kind) :
    (List.replicate n k).map σ.kind = List.replicate n (σ.kind k) := by
  simp

/-- What a signature has to keep of a substitution for encodings at `Te` to be encodings at `Te'`:
the types of the elements `i` are of the elements `σ.bag i`, kinds of bags and the elements that
quantifiers range over are kept, the functions at the elements `is` are at `is.map σ.bag` with the
kinds that `σ` makes of theirs, the functions at type arguments, the fields of sorts and the kind of
their type parameters keep their kinds, and the properties of kinds that encodings ask of them hold
of the kinds that `σ` makes of them. -/
structure Fits (N : Names) (S : Sig) (Te Te' : Nat → Ty → Prop) (σ : KSub) : Prop where
  closed : σ.Closed
  te : ∀ i T, Te i T → Te' (σ.bag i) T
  bag : ∀ i T k, Te i T → BagKind S i k → BagKind S (σ.bag i) (σ.kind k)
  funs : ∀ f is tps ks k, ElemTys Te is tps → S.funs f is = some (ks, k) →
    S.funs f (is.map σ.bag) = some (ks.map σ.kind, σ.kind k)
  total : ∀ f is tps, ElemTys Te is tps → S.total f is = true → S.total f (is.map σ.bag) = true
  unint : ∀ f is tps ks k, ElemTys Te is tps → S.unint f is = some (ks, k) →
    S.unint f (is.map σ.bag) = some (ks.map σ.kind, σ.kind k)
  funsAt : ∀ f tps ks k, S.funsAt f tps = some (ks, k) → S.funsAt f tps = some (ks.map σ.kind, σ.kind k)
  ctors : ∀ c s fs, S.ctors c = some (s, fs) → ∀ p ∈ fs, σ.kind p.2 = p.2
  pctors : ∀ c s fs, S.pctors c = some (s, fs) → ∀ p ∈ fs, σ.kind p.2 = p.2
  paramKind : σ.kind S.paramKind = S.paramKind
  mergeTys : ∀ (T0 : Nat → Ty) tps, S.mergeTys (fun i => T0 (σ.bag i)) tps → S.mergeTys T0 tps
  /-- The calls of `Sig.erased` are at kinds without functions (`Encodes.callPoly`): the substitution
  keeps these where the signature has such calls. -/
  noFn : ∀ f, S.erased f = true → ∀ k, NoFn S k → NoFn S (σ.kind k)
  keyTy : ∀ k t, S.keyTy Te k t → S.keyTy Te' (σ.kind k) t

/-- What a signature has to keep of a substitution for the encodings of lambdas: what the kinds of their
parameters are to the types (`Sig.lamTys`), and where it compares the functions of these kinds, the types of
the parameters have the kinds of comparisons. -/
def FitsCmp (N : Names) (S : Sig) (Te Te' : Nat → Ty → Prop) (σ : KSub) : Prop :=
  ∀ ks ts, S.lamTys Te ts ks → (S.cmpArgs ks = true → ArgTyAt S N Te (.TupleType ts) (.tuple ks)) →
    S.lamTys Te' ts (ks.map σ.kind) ∧
      (S.cmpArgs (ks.map σ.kind) = true → ArgTyAt S N Te' (.TupleType ts) (.tuple (ks.map σ.kind)))

/-- What a signature has to keep of a substitution for the encodings of quantifiers and of extensional
operations: the elements that quantifiers range over and their inhabited kinds, first-order kinds,
the kinds that extensional operations compare, and the refined and one-way types of parameters. -/
structure FitsQ (N : Names) (S : Sig) (Te Te' : Nat → Ty → Prop) (σ : KSub) : Prop where
  quant : ∀ i T, Te i T → S.quant i = true → S.quant (σ.bag i) = true
  inh : ∀ i T, Te i T → S.quant i = true → inhKind (S.elemKind i) = true →
    inhKind (S.elemKind (σ.bag i)) = true
  fo : ∀ k, Fo S k → Fo S (σ.kind k)
  cmpExt : ∀ k, CmpExt S k → CmpExt S (σ.kind k)
  refine : ∀ k x p p', S.refine Te [] k x p p' → S.refine Te' [] (σ.kind k) x p p'
  oneWay : ∀ Γ0 k t t', S.oneWay Te Γ0 k t t' →
    S.oneWay Te' (Γ0.map fun p => (p.1, σ.kind p.2)) (σ.kind k) t t'

/-- What a substitution has to keep of a signature for flat encodings to be flat: the kinds whose
equality needs no more fuel, and the flat functions. -/
structure FlatFits (S : Sig) (σ : KSub) : Prop where
  nb : ∀ k, Nb S k → Nb S (σ.kind k)
  flat : ∀ f is, S.flat f is = true → S.flat f (is.map σ.bag) = true

end KSub

section
variable {N : Names} {S : Sig} {Te Te' : Nat → Ty → Prop} {σ : KSub}

theorem ElemTys.subst (hσ : σ.Fits N S Te Te') {is : List Nat} {tps : List Ty} (h : ElemTys Te is tps) :
    ElemTys Te' (is.map σ.bag) tps := by
  induction h with
  | nil => exact .nil
  | cons h _ ih => exact .cons (hσ.te _ _ h) ih

/-- Types of elements at `Te'` give those at `Te`, for the elements of the substitution. -/
theorem TysAt.subst (hσ : σ.Fits N S Te Te') {O : Oracle} {Q : Nat → Bool} {T0 : Nat → Ty}
    {tys tys' : List TypeBinding} (h : TysAt O N Q Te' T0 tys tys') :
    TysAt O N (fun i => Q (σ.bag i)) Te (fun i => T0 (σ.bag i)) tys tys' :=
  ⟨fun i T hT => h.1 _ _ (hσ.te i T hT), fun i T hT => h.2.1 _ _ (hσ.te i T hT), h.2.2.1,
    fun i T hT hq => h.2.2.2 _ _ (hσ.te i T hT) hq⟩

/-- `InstKind` at the kinds that a substitution makes of them, where it keeps the kind of the type
parameters of sorts. -/
theorem InstKind.ksub {σ : KSub} {S : Sig} (hpk : σ.kind S.paramKind = S.paramKind) {G : List (Id × Kind)}
    {t : Ty} {k : Kind} (h : S.inst G t k) : S.inst (G.map fun p => (p.1, σ.kind p.2)) t (σ.kind k) := by
  induction h with
  | pure h => rw [KSub.kind_pureKind, hpk]; exact .pure h
  | tparam h => exact .tparam (by rw [lookup_map_snd, h]; rfl)
  | tupleNil => exact .tupleNil
  | tupleCons _ _ ih ihr =>
    simp only [KSub.kind_tuple, List.map_cons] at ihr ⊢
    exact .tupleCons ih ihr
  | app hs hl _ hp ih =>
    rw [KSub.kind_tuple] at ih
    rw [KSub.kind_app]
    exact .app hs hl ih hp

theorem ParamKind.subst (hσ : σ.Fits N S Te Te') (hQ : σ.FitsQ N S Te Te') {T T' : Ty} {k : Kind} (h : ParamKind S N Te T T' k) :
    ParamKind S N Te' T T' (σ.kind k) := by
  induction h with
  | elem h hq hk hT hn => exact .elem (hσ.te _ _ h) (hQ.quant _ _ h hq) (hσ.bag _ _ _ h hk) hT hn
  | pure h =>
    rw [KSub.kind_pureKind, hσ.paramKind]; exact .pure h
  | inst h hPc hw => exact .inst (by simpa using h.ksub hσ.paramKind) hPc hw
  | bag _ hk hT hA hA' hq ih =>
    rw [KSub.kind_bag]; exact .bag ih (hσ.bag _ _ _ hT hk) (hσ.te _ _ hT) hA hA' (hQ.quant _ _ hT hq)
  | set _ hk hA hA' hn ih => rw [KSub.kind_set]; exact .set ih (hQ.fo _ hk) hA hA' hn
  | map _ _ hf hA hA' hn hB hB' hm hkk ih iv =>
    rw [KSub.kind_map]; exact .map ih iv (hQ.fo _ hf) hA hA' hn hB hB' hm (hσ.keyTy _ _ hkk)
  | tupleNil => exact .tupleNil
  | tupleCons _ _ ih ir =>
    simp only [KSub.kind_tuple, List.map_cons] at ir ⊢; exact .tupleCons ih ir
  | refine _ hp ih => exact .refine ih (hQ.refine _ _ _ _ hp)

theorem ParamsOk.subst (hσ : σ.Fits N S Te Te') (hQ : σ.FitsQ N S Te Te') {b : Bool} {Γ : Id → Option Kind}
    {ps ps' : List Param} {ks : List Kind} (h : ParamsOk S N Te b Γ ps ps' ks) :
    ∀ {Γ' : Id → Option Kind}, (∀ x, Γ' x = (Γ x).map σ.kind) → ParamsOk S N Te' b Γ' ps ps' (ks.map σ.kind) := by
  have bind : ∀ {Γ Γ' : Id → Option Kind}, (∀ x, Γ' x = (Γ x).map σ.kind) → ∀ (x : Id) (k : Kind) y,
      bindKind Γ' x (σ.kind k) y = (bindKind Γ x k y).map σ.kind := by
    intro Γ Γ' hΓ x k y
    by_cases e : y = x <;> simp [bindKind, e, hΓ]
  induction h with
  | nil => exact fun _ => .nil
  | cons hk _ ih => exact fun hΓ => .cons (hk.subst hσ hQ) (ih (bind hΓ _ _))
  | oneWay hb hk hΓ0 _ ih =>
    exact fun hΓ => .oneWay hb (hQ.oneWay _ _ _ _ hk) (fun y ky hy => by
      rw [lookup_map_snd] at hy
      obtain ⟨k0, h0, rfl⟩ := Option.map_eq_some_iff.1 hy
      obtain ⟨g1, g2, g3⟩ := hΓ0 y k0 h0
      exact ⟨by rw [hΓ, g1]; rfl, g2, g3⟩) (ih (bind hΓ _ _))

/-- `ArgTy` at the types of elements that the substitution gives. -/
theorem ArgTy.subst {U U' : Nat → Ty → Prop} (hte : ∀ i T, U i T → U' (σ.bag i) T)
    (hbag : ∀ i T k, U i T → BagKind S i k → BagKind S (σ.bag i) (σ.kind k))
    (hq : ∀ i T, U i T → S.quant i = true → S.quant (σ.bag i) = true) (hpk : σ.kind S.paramKind = S.paramKind)
    (hfo : ∀ k, Fo S k → Fo S (σ.kind k)) (hky : ∀ k t, S.keyTy U k t → S.keyTy U' (σ.kind k) t)
    {t : Ty} {k : Kind} (h : ArgTy S N U t k) :
    ArgTy S N U' t (σ.kind k) := by
  induction h with
  | elem h hq' hk => exact .elem (hte _ _ h) (hq _ _ h hq') (hbag _ _ _ h hk)
  | refine _ ih => exact .refine ih
  | pure h hc he => rw [KSub.kind_pureKind, hpk]; exact .pure h hc he
  | inst h hc he hPc hw => exact .inst (by simpa using h.ksub hpk) hc he hPc hw
  | bag _ hk hT ih => rw [KSub.kind_bag]; exact .bag ih (hbag _ _ _ hT hk) (hte _ _ hT)
  | set _ hk hn ih => rw [KSub.kind_set]; exact .set ih (hfo _ hk) hn
  | map _ _ hk hn hm hkk ih iv => rw [KSub.kind_map]; exact .map ih iv (hfo _ hk) hn hm (hky _ _ hkk)
  | tupleNil => exact .tupleNil
  | tupleCons _ _ ih ir => simp only [KSub.kind_tuple, List.map_cons] at ir ⊢; exact .tupleCons ih ir

/-- `ArgTyAt` at `Te'`, where the substitution keeps the kinds of bags and the elements that quantifiers
range over of every element. -/
theorem ArgTyAt.subst (hte : ∀ i T, Te i T → Te' (σ.bag i) T)
    (hbag : ∀ i k, BagKind S i k → BagKind S (σ.bag i) (σ.kind k))
    (hq : ∀ i, S.quant i = true → S.quant (σ.bag i) = true) (hpk : σ.kind S.paramKind = S.paramKind)
    (hfo : ∀ k, Fo S k → Fo S (σ.kind k)) (htt : ∀ T0, S.elemTys T0 → S.elemTys fun i => T0 (σ.bag i))
    (hkt : ∀ (O : Oracle) T0, KeyAt O N S T0 → KeyAt O N S fun i => T0 (σ.bag i))
    (hky : ∀ (T0 : Nat → Ty) k t, S.keyTy (fun i T => T = T0 (σ.bag i)) k t → S.keyTy (fun i T => T = T0 i) (σ.kind k) t)
    {t : Ty} {k : Kind} (h : ArgTyAt S N Te t k) :
    ArgTyAt S N Te' t (σ.kind k) := by
  intro O hO T0 he hE hK tys tys' hT
  exact (h O hO (fun i => T0 (σ.bag i)) (fun i => he _) (htt _ hE) (hkt _ _ hK) tys tys'
    ⟨fun i T hT' => hT.1 _ _ (hte i T hT'), fun i T hT' => hT.2.1 _ _ (hte i T hT'), hT.2.2.1,
      fun _ _ _ h => nomatch h⟩).subst
    (U' := fun i T => T = T0 i) (fun _ _ h => h) (fun i _ k _ h => hbag i k h) (fun i _ _ h => hq i h)
    hpk hfo (hky T0)

theorem Inhab.subst (hσ : σ.Fits N S Te Te') (hQ : σ.FitsQ N S Te Te') {t : Ty} (h : Inhab S Te t) :
    Inhab S Te' t := by
  cases h with
  | int => exact .int
  | bool => exact .bool
  | elem h hq hi => exact .elem (hσ.te _ _ h) (hQ.quant _ _ h hq) (hQ.inh _ _ h hq hi)

theorem Total.subst (hσ : σ.Fits N S Te Te') {Γ Γ' : Id → Option Kind}
    (hΓ : ∀ x, Γ' x = (Γ x).map σ.kind) {e : Expr} {k : Kind} (h : Total S Γ e k) :
    Total S Γ' e (σ.kind k) := by
  induction h generalizing Γ' with
  | var x k h => exact .var x _ (by rw [hΓ, h]; rfl)
  | int n => exact .int n
  | bool b => exact .bool b
  | bvLit sg w x => exact .bvLit sg w x
  | strLit cs => exact .strLit cs
  | plus _ _ iha ihb => exact .plus (iha hΓ) (ihb hΓ)
  | minus _ _ iha ihb => exact .minus (iha hΓ) (ihb hΓ)
  | times _ _ iha ihb => exact .times (iha hΓ) (ihb hΓ)
  | uminus _ iha => exact .uminus (iha hΓ)
  | lt _ _ iha ihb => exact .lt (iha hΓ) (ihb hΓ)
  | gt _ _ iha ihb => exact .gt (iha hΓ) (ihb hΓ)
  | le _ _ iha ihb => exact .le (iha hΓ) (ihb hΓ)
  | ge _ _ iha ihb => exact .ge (iha hΓ) (ihb hΓ)
  | not _ iha => exact .not (iha hΓ)
  | ite _ _ _ ihc iha ihb => exact .ite (ihc hΓ) (iha hΓ) (ihb hΓ)
  | let_ x _ _ iha ihb =>
    refine .let_ x (iha hΓ) (ihb fun y => ?_)
    by_cases hy : y = x <;> simp [hy, hΓ]
  | tupleNil => exact .tupleNil
  | tupleCons _ _ ihe ihr =>
    have := ihr hΓ
    simp only [KSub.kind_tuple, List.map_cons] at this ⊢
    exact .tupleCons (ihe hΓ) this
  | adt tps hc hi _ iha =>
    have := iha hΓ
    simp only [KSub.kind_tuple, List.map_map] at this
    rw [List.map_congr_left (f := σ.kind ∘ Prod.snd) (g := Prod.snd) fun p hp => hσ.ctors _ _ _ hc p hp] at this
    exact .adt tps hc hi this

theorem InvCall.subst (hσ : σ.Fits N S Te Te') {b : Bool} (hb : b = true → σ.FlatFits S)
    {cl u : Bool} {g : Id} {tps : List Ty} {k : Kind}
    (h : InvCall S Te cl u g tps k) : InvCall S Te' cl (u && b) g tps (σ.kind k) := by
  obtain ⟨kb, hkb, h | ⟨h1, h2, h3⟩⟩ := h
  · obtain ⟨is, h1, h2, h3, h4⟩ := h
    have e : σ.kind kb = kb := by subst hkb; rfl
    obtain ⟨tps0, h0⟩ : ∃ tps0, ElemTys Te is tps0 := h2.elim (⟨_, ·⟩) (⟨_, ·.2⟩)
    have hf := hσ.funs _ _ _ _ _ h0 h1
    simp only [List.map_cons, List.map_nil, e] at hf
    refine ⟨kb, hkb, .inl ⟨is.map σ.bag, hf, h2.imp (·.subst hσ) fun h => ⟨h.1, h.2.subst hσ⟩,
      fun hu' => ?_, fun hc => hσ.total _ _ _ h0 (h4 hc)⟩⟩
    simp only [Bool.and_eq_true] at hu'
    exact (hb hu'.2).flat _ _ (h3 hu'.1)
  · have e : σ.kind kb = kb := by subst hkb; rfl
    refine ⟨kb, hkb, .inr ⟨?_, by rw [h2, Bool.false_and], h3⟩⟩
    have := hσ.funsAt _ _ _ _ h1
    simpa only [List.map_cons, List.map_nil, e] using this

theorem truthKind_subst {ka : Kind} {a : Expr} {u cl : Bool} (b : Bool) (h : TruthKind ka a u cl) :
    TruthKind (σ.kind ka) a (u && b) cl := by
  rcases h with rfl | h | ⟨rfl, h1, h2⟩
  · exact .inl rfl
  · exact .inr (.inl h)
  · exact .inr (.inr ⟨rfl, by rw [h1, Bool.false_and], h2⟩)

theorem lookup_zip_map (f : Kind → Kind) : ∀ (xs : List Id) (ks : List Kind) (x : Id),
    (xs.zip (ks.map f)).lookup x = ((xs.zip ks).lookup x).map f
  | [], _, _ => rfl
  | _ :: _, [], _ => rfl
  | y :: xs, k :: ks, x => by
    simp only [List.map_cons, List.zip_cons_cons, List.lookup]
    split <;> simp_all [lookup_zip_map f xs ks x]


theorem fieldKind_mem : ∀ {fs : List (Id × Kind)} {sel : Id} {k : Kind}, fieldKind fs sel = some k →
    ∃ p ∈ fs, p.2 = k
  | [], _, _, h => by simp [fieldKind] at h
  | (f, k') :: fs, sel, k, h => by
    simp only [fieldKind] at h
    split at h
    · cases h; exact ⟨_, List.mem_cons_self, rfl⟩
    · obtain ⟨p, hp, e⟩ := fieldKind_mem h
      exact ⟨p, List.mem_cons_of_mem _ hp, e⟩

theorem zip_map_snd (f : Kind → Kind) : ∀ (xs : List Id) (ks : List Kind),
    xs.zip (ks.map f) = (xs.zip ks).map fun p => (p.1, f p.2)
  | [], _ => rfl
  | _ :: _, [] => rfl
  | x :: xs, k :: ks => by simp only [List.map_cons, List.zip_cons_cons, zip_map_snd f xs ks]

theorem nbU {S : Sig} {b u : Bool} (hb : b = true → σ.FlatFits S) {k : Kind}
    (hu : u = true → Nb S k) (h : (u && b) = true) : Nb S (σ.kind k) := by
  simp only [Bool.and_eq_true] at h
  exact (hb h.2).nb _ (hu h.1)

theorem upd_some {Γ Γ' : Id → Option Kind} (hΓ : ∀ x, Γ' x = (Γ x).map σ.kind) (x : Id) (k : Kind) :
    ∀ y, (fun y => if y = x then some (σ.kind k) else Γ' y) y =
      ((fun y => if y = x then some k else Γ y) y).map σ.kind := by
  intro y; by_cases hy : y = x <;> simp [hy, hΓ]

theorem upd_none {Γ Γ' : Id → Option Kind} (hΓ : ∀ x, Γ' x = (Γ x).map σ.kind) (x : Id) :
    ∀ y, (fun y => if y = x then none else Γ' y) y = ((fun y => if y = x then none else Γ y) y).map σ.kind := by
  intro y; by_cases hy : y = x <;> simp [hy, hΓ]

/-- The constructs whose encodings ask more of a substitution (`KSub.FitsQ`): quantifiers and
extensional operations. -/
def isQ : Expr → Bool
  | .Forall _ _ | .ExtEquals _ _ | .ExtElementOfSet _ _ | .ExtSubsetOf _ _ => true
  | _ => false

/-- Lambdas, whose encodings ask `KSub.FitsCmp` of a substitution. -/
def isLam : Expr → Bool
  | .Lambda _ _ => true
  | _ => false

theorem anyPairs_append (p : Expr → Bool) (q : Ty → Bool) : ∀ l1 l2 : List ExprPair,
    anyPairs p q (l1 ++ l2) = (anyPairs p q l1 || anyPairs p q l2)
  | [], _ => by simp [anyPairs]
  | .ExprPair a b :: l1, l2 => by
    simp only [List.cons_append, anyPairs, anyPairs_append p q l1 l2, Bool.or_assoc]

theorem anyPairs_zipWith (p : Expr → Bool) (q : Ty → Bool) : ∀ (ks vs : List Expr),
    anyPairs p q (List.zipWith ExprPair.ExprPair ks vs) = false → ks.length = vs.length →
      anyL p q ks = false ∧ anyL p q vs = false
  | [], [], _, _ => by simp [anyL]
  | k :: ks, v :: vs, h, hl => by
    simp only [List.zipWith_cons_cons, anyPairs, Bool.or_eq_false_iff] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    have := anyPairs_zipWith p q ks vs h3 (by simpa using hl)
    simp only [anyL, h1, h2, this, Bool.or_self, and_self]
  | [], _ :: _, _, hl | _ :: _, [], _, hl => by simp at hl

theorem anyL_primOp {e e' : Expr} {es es' : List Expr} {ks : List Inox.Prim.PrimK} {k : Inox.Prim.PrimK}
    (hp : Inox.Prim.PrimOp e e' es es' ks k) (h : anyE isQ (fun _ => false) e = false) :
    anyL isQ (fun _ => false) es = false := by
  cases hp <;> simp_all [anyE, anyL, isQ]

theorem anyL_primOpL {e e' : Expr} {es es' : List Expr} {ks : List Inox.Prim.PrimK} {k : Inox.Prim.PrimK}
    (hp : Inox.Prim.PrimOp e e' es es' ks k) (h : anyE isLam (fun _ => false) e = false) :
    anyL isLam (fun _ => false) es = false := by
  cases hp <;> simp_all [anyE, anyL, isLam]

set_option linter.unusedTactic false in
/-- The encodings of tuples have as many components as their kinds. -/
theorem Encodes.tuple_length {N : Names} {S : Sig} {Te : Nat → Ty → Prop} {cl : Bool}
    {Γ : Id → Option Kind} {e e' : Expr} {k : Kind} {u : Bool} (h : Encodes N S Te cl Γ e e' k u) :
    ∀ {es ks}, e = .Tuple es → k = .tuple ks → es.length = ks.length := by
  induction h <;> intro es ks he hk <;> (try cases he) <;> (try cases hk) <;> try rfl
  case tupleCons ih => simp only [List.length_cons, ih rfl rfl]
  case primOp hk _ => cases ‹Prim.PrimK› <;> cases hk
  case rebuild ih => exact ih rfl rfl

set_option hygiene false in
/-- Gives `KSub.FitsQ` or the absence of the constructs of `isQ`, and `KSub.FitsCmp` or the absence of
lambdas, in a subexpression. -/
local macro "qs" : tactic => `(tactic|
  exact ⟨Or.imp_right (fun h => by
    (simp only [anyE, anyL, anyPairs, anyPairs_append, isQ, Bool.or_eq_false_iff, Bool.false_or,
      Bool.or_false] at h ⊢) <;>
      simp only [h]) hQ.1,
    Or.imp_right (fun h => by
    (simp only [anyE, anyL, anyPairs, anyPairs_append, isLam, Bool.or_eq_false_iff, Bool.false_or,
      Bool.or_false] at h ⊢) <;>
      simp only [h]) hQ.2⟩)

/-- Closes a premise of a constructor of `Encodes` at the substitution. -/
local macro "sb" : tactic => `(tactic| first
  | assumption
  | exact KSub.Fits.te ‹_› _ _ ‹_›
  | exact KSub.Fits.bag ‹_› _ _ _ ‹_› ‹_›
  | exact ElemTys.subst ‹_› ‹_›
  | exact truthKind_subst _ ‹_›
  | (apply_assumption <;> first | assumption | exact upd_some ‹_› _ _ | exact upd_none ‹_› _ | qs)
  | (intros; first
    | exact InvCall.subst ‹_› ‹_› (by apply_assumption <;> assumption)
    | exact Total.subst ‹_› ‹_› (by apply_assumption <;> assumption)
    | exact KSub.Fits.total ‹_› _ _ _ ‹_› (by apply_assumption <;> assumption)
    | exact Inhab.subst ‹_› ‹_› (by apply_assumption <;> assumption)
    | (apply_assumption <;> assumption)))

/-- The components of a rebuilt tuple under a substitution of kinds. -/
theorem rebuildComps_subst (hσ : σ.Fits N S Te Te') : ∀ {ks : List Kind} {Ts : List (Option Ty)},
    Inox.Bags.Pairs (RebuildComp S N Te) ks Ts → Inox.Bags.Pairs (RebuildComp S N Te') (ks.map σ.kind) Ts
  | _, _, .nil => .nil
  | _, _, @Inox.Bags.Pairs.cons _ _ _ k T _ _ h hr => by
    refine .cons ?_ (rebuildComps_subst hσ hr)
    rcases T with _ | A
    · trivial
    · obtain ⟨i, rfl, hA, ht⟩ := h
      exact ⟨σ.bag i, by simp only [KSub.kind_bag], hA, fun O hO T0 tys tys' hT => ht O hO _ tys tys' (hT.subst hσ)⟩

set_option linter.unusedTactic false in
set_option maxHeartbeats 1000000 in
/-- **Encodings at other elements**: an encoding at the types of elements `Te` is one at `Te'` of the
kinds that the substitution `σ` makes of the kinds of the variables and of the expression, where the
signature keeps `σ` (`KSub.Fits`). -/
theorem Encodes.subst (hσ : σ.Fits N S Te Te') (b : Bool) (hb : b = true → σ.FlatFits S)
    (hfl : b = false → S.flatFns = false) {cl : Bool} {Γ : Id → Option Kind} {e e' : Expr}
    {k : Kind} {u : Bool} (h : Encodes N S Te cl Γ e e' k u) :
    (σ.FitsQ N S Te Te' ∨ anyE isQ (fun _ => false) e = false) ∧
      (σ.FitsCmp N S Te Te' ∨ anyE isLam (fun _ => false) e = false) →
    ∀ {Γ' : Id → Option Kind}, (∀ x, Γ' x = (Γ x).map σ.kind) →
      Encodes N S Te' cl Γ' e e' (σ.kind k) (u && b) := by
  induction h <;> intro hQ Γ' hΓ
  case var x k h => exact .var x _ (by rw [hΓ, h]; rfl)
  case int => exact .int _
  case bool => exact .bool _
  case plus => apply Encodes.plus <;> sb
  case minus => apply Encodes.minus <;> sb
  case lt => apply Encodes.lt <;> sb
  case gt => apply Encodes.gt <;> sb
  case le => apply Encodes.le <;> sb
  case ge => apply Encodes.ge <;> sb
  case times => apply Encodes.times <;> sb
  case idiv => apply Encodes.idiv <;> sb
  case irem => apply Encodes.irem <;> sb
  case imod => apply Encodes.imod <;> sb
  case uminus => apply Encodes.uminus <;> sb
  case eq _ _ _ _ _ _ _ k hu _ _ iha ihb =>
    exact .eq (k := σ.kind k) (nbU hb hu) (iha (by qs) hΓ) (ihb (by qs) hΓ)
  case not => apply Encodes.not <;> sb
  case andNil => exact .andNil
  case andCons => apply Encodes.andCons <;> sb
  case orNil => exact .orNil
  case orCons => apply Encodes.orCons <;> sb
  case implies => apply Encodes.implies <;> sb
  case ite => apply Encodes.ite <;> sb
  case let_ _ _ _ x _ _ _ _ _ _ _ _ iha ihb => exact .let_ x (iha (by qs) hΓ) (ihb (by qs) (upd_some hΓ x _))
  case assume => apply Encodes.assume <;> sb
  case empty => apply Encodes.empty <;> first | sb | exact (hσ.bag _ _ _ ‹_› ⟨Or.inl rfl, ‹_›⟩).2
  case single => apply Encodes.single <;> sb
  case singleZero => apply Encodes.singleZero <;> sb
  case singleIf => apply Encodes.singleIf <;> sb
  case singleLet => apply Encodes.singleLet <;> sb
  case snoc _ _ i T hT ps e e' m m' b' k base A hA hk b x y hxb hyb hy _ _ _ ihb ihe ihm =>
    refine .snoc _ (hσ.te _ _ hT) hA (hσ.bag _ _ _ hT hk) b x y hxb hyb hy (ihb (by qs) hΓ) (ihe (by qs) (upd_none hΓ b))
      (ihm (by qs) fun z => ?_)
    by_cases h1 : z = x <;> by_cases h2 : z = b <;> simp [h1, h2, hΓ]
  case add => apply Encodes.add <;> sb
  case union => apply Encodes.union <;> sb
  case difference => apply Encodes.difference <;> sb
  case intersection => apply Encodes.intersection <;> sb
  case mult => apply Encodes.mult <;> sb
  case tupleNil => exact .tupleNil
  case tupleCons _ _ _ _ _ _ _ _ _ _ _ ihe ihr =>
    have := ihr (by qs) hΓ
    simp only [KSub.kind_tuple, List.map_cons] at this ⊢
    exact .tupleCons (ihe (by qs) hΓ) this
  case tupleSelect _ _ _ _ _ _ _ i _ hk iht =>
    have := iht (by qs) hΓ
    rw [KSub.kind_tuple] at this
    exact .tupleSelect i this (σ.nthKind_map _ i hk)
  case adt _ _ _ c s fs tps tps' es es' hc htps hnb hi _ iha =>
    have := iha (by qs) hΓ
    simp only [KSub.kind_tuple, List.map_map] at this
    rw [List.map_congr_left (f := σ.kind ∘ Prod.snd) (g := Prod.snd) fun p hp => hσ.ctors _ _ _ hc p hp] at this
    exact .adt tps tps' hc htps hnb (fun g hg => InvCall.subst hσ hb (hi g hg)) this
  case sel _ _ _ _ _ s sel k _ hk ihe =>
    refine .sel sel (ihe (by qs) hΓ) fun c fs hc k' hf => ?_
    rw [← hk c fs hc k' hf]
    obtain ⟨p, hp, rfl⟩ := fieldKind_mem hf
    exact (hσ.ctors _ _ _ hc p hp).symm
  case isCtor => apply Encodes.isCtor <;> sb
  case adtApp cl _ u c s fs ks tps tps' es es' hc _ htps hnb hi iha =>
    have := iha (by qs) hΓ
    rw [KSub.kind_tuple, σ.substFields_map hσ.closed ks fs (hσ.pctors _ _ _ hc)] at this
    have hi' : ∀ g, S.invs s = some g → InvCall S Te' cl (u && b) g tps (.app s (ks.map σ.kind)) :=
      fun g hg => by have := InvCall.subst hσ hb (hi g hg); rwa [KSub.kind_app] at this
    rw [KSub.kind_app]
    exact .adtApp tps tps' hc this htps hnb hi'
  case selApp _ _ _ _ _ s ks sel k _ hk ihe =>
    have := ihe (by qs) hΓ
    rw [KSub.kind_app] at this
    refine .selApp sel this fun c fs hc k' hf => ?_
    rw [← hk c fs hc k' hf, σ.kind_substKind hσ.closed]
    obtain ⟨p, hp, rfl⟩ := fieldKind_mem hf
    rw [hσ.pctors _ _ _ hc p hp]
  case isCtorApp _ _ _ _ _ _ _ c _ ihe =>
    have := ihe (by qs) hΓ
    rw [KSub.kind_app] at this
    exact .isCtorApp c this
  case callPoly _ _ _ f is tps ks k es es' hf hts hnb hu hcl _ iha =>
    have := iha (by qs) hΓ
    rw [KSub.kind_tuple] at this
    have hts' : ElemTys Te is tps ∨ ElemTys Te is (erase_all tps) := hts.imp id fun h => h.2.1
    obtain ⟨tps0, hts0⟩ : ∃ tps0, ElemTys Te is tps0 := hts'.elim (⟨_, ·⟩) (⟨_, ·⟩)
    exact .callPoly (is := is.map σ.bag) (hσ.funs _ _ _ _ _ hts0 hf)
      (hts.imp (·.subst hσ) fun h => ⟨h.1, h.2.1.subst hσ, hσ.noFn f h.1 k h.2.2⟩) hnb
      (fun h => by simp only [Bool.and_eq_true] at h; exact (hb h.2).flat _ _ (hu h.1))
      (fun h => hσ.total _ _ _ hts0 (hcl h)) this
  case callAt _ _ f tps ks k es es' hf _ hnb hcl iha =>
    have := iha (by qs) hΓ
    rw [KSub.kind_tuple] at this
    exact .callAt (hσ.funsAt _ _ _ _ hf) this hnb hcl
  case mapMerge _ _ f g kk kv tps m m' a a' b b' hS hl ht _ _ _ ihm iha ihb =>
    have h1 := ihm (by qs) hΓ
    have h2 := iha (by qs) hΓ
    have h3 := ihb (by qs) hΓ
    rw [KSub.kind_set] at h1
    rw [KSub.kind_map] at h2 h3 ⊢
    exact .mapMerge hS hl (fun O hO T0 tys tys' hT => hσ.mergeTys _ _ (ht O hO _ tys tys' (hT.subst hσ)))
      h1 h2 h3
  case mapMergeOp _ _ kk kv _ _ _ _ _ _ _ _ _ ihm iha ihb =>
    have h1 := ihm (by qs) hΓ
    have h2 := iha (by qs) hΓ
    have h3 := ihb (by qs) hΓ
    rw [KSub.kind_set] at h1
    rw [KSub.kind_map] at h2 h3 ⊢
    exact .mapMergeOp h1 h2 h3
  case drop _ _ d i T e e' hS hT0 ht hpf _ ih =>
    have h1 := ih hQ hΓ
    rw [KSub.kind_bag, Bool.false_and] at h1
    rw [KSub.kind_bag, Bool.false_and]
    exact .drop hS hT0 (fun O hO T0 tys tys' hT => ht O hO _ tys tys' (hT.subst hσ)) hpf h1
  case rebuild _ _ d ks Ts e e' es' hS hTs hne hpf hl _ hes ih =>
    have h1 := ih hQ hΓ
    rw [KSub.kind_tuple, Bool.false_and] at h1
    rw [KSub.kind_tuple, Bool.false_and]
    exact .rebuild hS (rebuildComps_subst hσ hTs) hne hpf hl h1 hes
  case lambda _ _ u cb ub hub hcb Γ0 ps ps' body body' ks k hΓ0 hfree hfree' hp _ hps hnb hty hlt ihb =>
    have hfl' := (hQ.2.resolve_right (by simp [anyE, isLam])) _ _ hlt hty
    rw [KSub.kind_fn]
    have hub' : S.flatFns = true ∨ (u && b) = true → (ub && b) = true := by
      intro h
      cases b with
      | false =>
        rcases h with h | h
        · rw [hfl rfl] at h; cases h
        · simp at h
      | true => simp only [Bool.and_true] at h ⊢; exact hub h
    refine .lambda (ub := ub && b) hub' hcb (Γ0.map fun p => (p.1, σ.kind p.2)) ?_ ?_ ?_ hp (ihb (by qs) ?_) hps hnb hfl'.2 hfl'.1
    · intro p hp
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
      rw [hΓ, hΓ0 q hq]; rfl
    · intro p hp
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
      exact hfree q hq
    · intro p hp
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
      exact hfree' q hq
    · intro x
      rw [← lookup_map_snd σ.kind, List.map_append, zip_map_snd]
  case app _ _ _ f f' es es' ks k hub hcl _ _ ihf iha =>
    have h1 := ihf (by qs) hΓ
    have h2 := iha (by qs) hΓ
    rw [KSub.kind_fn] at h1
    rw [KSub.kind_tuple] at h2
    exact .app (fun h => hub (by simp only [Bool.and_eq_true] at h; exact h.1)) hcl h1 h2
  case forall_ _ cb _ _ ub hub hcb ps ps' body body' ks kb bq h2 hk hkb _ ihb =>
    have hQ' := hQ.1.resolve_right (by simp [anyE, isQ])
    refine .forall_ (ub := ub && b)
      (fun h => by simp only [Bool.and_eq_true] at h ⊢; exact ⟨hub h.1, h.2⟩) hcb
      (fun h => h2 (h.imp (fun h => by simp only [Bool.and_eq_true] at h; exact h.1) id))
      (hk.subst hσ hQ' hΓ) (truthKind_subst b hkb) (ihb (by qs) fun x => ?_)
    rw [lookup_zip_map, hΓ]
    dsimp only
    cases ((param_ids ps).zip ks).lookup x <;> rfl
  case forallUnused _ cb _ _ ub hub hcb ps body body' kb hps hkb _ ihb =>
    have hQ' := hQ.1.resolve_right (by simp [anyE, isQ])
    refine .forallUnused (ub := ub && b)
      (fun h => by simp only [Bool.and_eq_true] at h ⊢; exact ⟨hub h.1, h.2⟩) hcb
      (fun p hp => (hps p hp).subst hσ hQ') (truthKind_subst b hkb)
      (ihb (by qs) fun x => ?_)
    by_cases hx : x ∈ param_ids ps <;> simp [hx, hΓ]
  case propNot _ _ _ _ _ _ hka _ iha => exact .propNot (truthKind_subst b hka) (iha (by qs) hΓ)
  case propImplies _ _ _ _ _ _ _ _ _ hka _ hkb _ iha ihb =>
    exact .propImplies (truthKind_subst b hka) (iha (by qs) hΓ) (truthKind_subst b hkb) (ihb (by qs) hΓ)
  case propEquals _ _ _ _ _ _ _ _ _ hka _ hkb _ iha ihb =>
    exact .propEquals (truthKind_subst b hka) (iha (by qs) hΓ) (truthKind_subst b hkb) (ihb (by qs) hΓ)
  case propIf _ _ _ _ _ _ _ _ _ _ _ _ hkc _ hka _ hkb _ ihc iha ihb =>
    exact .propIf (truthKind_subst b hkc) (ihc (by qs) hΓ) (truthKind_subst b hka) (iha (by qs) hΓ) (truthKind_subst b hkb) (ihb (by qs) hΓ)
  case propAndNil => exact .propAndNil
  case propAndCons _ _ _ _ _ _ _ _ hka _ _ iha ihr => exact .propAndCons (truthKind_subst b hka) (iha (by qs) hΓ) (ihr (by qs) hΓ)
  case propOrNil => exact .propOrNil
  case propOrCons _ _ _ _ _ _ _ _ hka _ _ iha ihr => exact .propOrCons (truthKind_subst b hka) (iha (by qs) hΓ) (ihr (by qs) hΓ)
  case propAssume _ _ _ _ _ _ _ _ _ hcl hkp _ _ ihp ihb =>
    exact .propAssume hcl (truthKind_subst b hkp) (ihp (by qs) hΓ) (ihb (by qs) hΓ)
  case uninterp _ _ _ is f tps ks k es es' hf hts hnb hu hcl _ iha =>
    have := iha (by qs) hΓ
    rw [KSub.kind_tuple] at this
    exact .uninterp (is := is.map σ.bag) (hσ.unint _ _ _ _ _ hts hf) (hts.subst hσ) hnb
      (fun h => by simp only [Bool.and_eq_true] at h; exact (hb h.2).flat _ _ (hu h.1)) (fun h => hσ.total _ _ _ hts (hcl h)) this
  case error => exact .error _
  case frac => exact .frac _ _
  case bvLit => apply Encodes.bvLit <;> sb
  case div => apply Encodes.div <;> sb
  case toSigned => apply Encodes.toSigned <;> sb
  case strLit => apply Encodes.strLit <;> sb
  case strConcat => apply Encodes.strConcat <;> sb
  case strLen => apply Encodes.strLen <;> sb
  case substr => apply Encodes.substr <;> sb
  case toUnsigned => apply Encodes.toUnsigned <;> sb
  case primOp _ _ _ e e' es es' ks k hp _ kk hk iha =>
    subst hk
    have := iha ⟨hQ.1.imp_right fun h => by simp only [anyE, isQ, Bool.false_or]; exact anyL_primOp hp h,
      hQ.2.imp_right fun h => by simp only [anyE, isLam, Bool.false_or]; exact anyL_primOpL hp h⟩ hΓ
    have e1 : (ks.map primKind).map σ.kind = ks.map primKind := by
      simp only [List.map_map, Function.comp_def, KSub.kind_primKind]
    rw [KSub.kind_tuple, e1] at this
    exact .primOp hp this (σ.kind_primKind k)
  case mapEmpty _ _ _ kk kv d d' kt vt hkt hvt _ hkk ihd =>
    rw [KSub.kind_map]; exact .mapEmpty hkt hvt (ihd (by qs) hΓ) (hσ.keyTy _ _ hkk)
  case mapLit _ _ _ kk kv ks ks' vs vs' d d' kt vt hu hkt hvt _ hvs _ hkk ihks ihvs ihd =>
    have hl : ks.length = vs.length := by
      have := hvs.tuple_length rfl rfl
      simp only [List.length_replicate] at this; exact this.symm
    have hz : ∀ h : anyE isQ (fun _ => false) (.FiniteMap (List.zipWith ExprPair.ExprPair ks vs) d kt vt) = false,
        anyL isQ (fun _ => false) ks = false ∧ anyL isQ (fun _ => false) vs = false ∧
          anyE isQ (fun _ => false) d = false := fun h => by
      simp only [anyE, isQ, Bool.false_or, Bool.or_eq_false_iff, and_true] at h
      exact ⟨(anyPairs_zipWith _ _ ks vs h.1 hl).1, (anyPairs_zipWith _ _ ks vs h.1 hl).2, h.2⟩
    have hzL : ∀ h : anyE isLam (fun _ => false) (.FiniteMap (List.zipWith ExprPair.ExprPair ks vs) d kt vt) = false,
        anyL isLam (fun _ => false) ks = false ∧ anyL isLam (fun _ => false) vs = false ∧
          anyE isLam (fun _ => false) d = false := fun h => by
      simp only [anyE, isLam, Bool.false_or, Bool.or_eq_false_iff, and_true] at h
      exact ⟨(anyPairs_zipWith _ _ ks vs h.1 hl).1, (anyPairs_zipWith _ _ ks vs h.1 hl).2, h.2⟩
    have h1 := ihks ⟨hQ.1.imp_right fun h => by simp only [anyE, isQ, Bool.false_or]; exact (hz h).1,
      hQ.2.imp_right fun h => by simp only [anyE, isLam, Bool.false_or]; exact (hzL h).1⟩ hΓ
    have h2 := ihvs ⟨hQ.1.imp_right fun h => by simp only [anyE, isQ, Bool.false_or]; exact (hz h).2.1,
      hQ.2.imp_right fun h => by simp only [anyE, isLam, Bool.false_or]; exact (hzL h).2.1⟩ hΓ
    rw [KSub.kind_tuple, KSub.kind_replicate] at h1 h2
    rw [KSub.kind_map]
    exact .mapLit (nbU hb hu) hkt hvt h1 h2 (ihd ⟨hQ.1.imp_right fun h => (hz h).2.2, hQ.2.imp_right fun h => (hzL h).2.2⟩ hΓ) (hσ.keyTy _ _ hkk)
  case mapApply _ _ _ kk kv m m' k k' hu _ _ ihm ihk =>
    have h1 := ihm (by qs) hΓ
    rw [KSub.kind_map] at h1
    exact .mapApply (nbU hb hu) h1 (ihk (by qs) hΓ)
  case mapUpdated _ _ _ kk kv m m' k k' w w' hu _ _ _ ihm ihk ihw =>
    have h1 := ihm (by qs) hΓ
    rw [KSub.kind_map] at h1 ⊢
    exact .mapUpdated (nbU hb hu) h1 (ihk (by qs) hΓ) (ihw (by qs) hΓ)
  case setEmpty _ _ _ k t ht => rw [KSub.kind_set]; exact .setEmpty _ ht
  case setLit _ _ _ k es es' t hu ht _ iha =>
    have h1 := iha (by qs) hΓ
    rw [KSub.kind_tuple, KSub.kind_replicate] at h1
    rw [KSub.kind_set]
    exact .setLit (nbU hb hu) ht h1
  case setAdd _ _ _ k a a' e e' hu _ _ iha ihe =>
    have h1 := iha (by qs) hΓ
    rw [KSub.kind_set] at h1 ⊢
    exact .setAdd (nbU hb hu) h1 (ihe (by qs) hΓ)
  case member _ _ _ k e e' a a' hu _ _ ihe iha =>
    have h1 := iha (by qs) hΓ
    rw [KSub.kind_set] at h1
    exact .member (nbU hb hu) (ihe (by qs) hΓ) h1
  case subset _ _ _ k a a' b b' hu _ _ iha ihb =>
    have h1 := iha (by qs) hΓ
    have h2 := ihb (by qs) hΓ
    rw [KSub.kind_set] at h1 h2
    exact .subset (nbU hb hu) h1 h2
  case setUnion _ _ _ k a a' b b' hu _ _ iha ihb =>
    have h1 := iha (by qs) hΓ
    have h2 := ihb (by qs) hΓ
    rw [KSub.kind_set] at h1 h2 ⊢
    exact .setUnion (nbU hb hu) h1 h2
  case setInter _ _ _ k a a' b b' hu _ _ iha ihb =>
    have h1 := iha (by qs) hΓ
    have h2 := ihb (by qs) hΓ
    rw [KSub.kind_set] at h1 h2 ⊢
    exact .setInter (nbU hb hu) h1 h2
  case setDiff _ _ _ k a a' b b' hu _ _ iha ihb =>
    have h1 := iha (by qs) hΓ
    have h2 := ihb (by qs) hΓ
    rw [KSub.kind_set] at h1 h2 ⊢
    exact .setDiff (nbU hb hu) h1 h2
  case extEquals _ _ _ k a a' b b' hc _ _ iha ihb =>
    have hQ' := hQ.1.resolve_right (by simp [anyE, isQ])
    exact .extEquals (hQ'.cmpExt _ hc) (iha (by qs) hΓ) (ihb (by qs) hΓ)
  case extMember _ _ _ k a a' b b' hc _ _ iha ihb =>
    have hQ' := hQ.1.resolve_right (by simp [anyE, isQ])
    have h2 := ihb (by qs) hΓ
    rw [KSub.kind_set] at h2
    exact .extMember (hQ'.cmpExt _ hc) (iha (by qs) hΓ) h2
  case extSubset _ _ _ k a a' b b' hc _ _ iha ihb =>
    have hQ' := hQ.1.resolve_right (by simp [anyE, isQ])
    have h1 := iha (by qs) hΓ
    have h2 := ihb (by qs) hΓ
    rw [KSub.kind_set] at h1 h2
    exact .extSubset (hQ'.cmpExt _ hc) h1 h2


/-- `Encodes.subst` at a lambda whose body has no lambdas, where the signature compares the functions
of the kinds of the lambda at the substitution only as `hC` says. -/
theorem Encodes.subst_lambda (hσ : σ.Fits N S Te Te') (b : Bool) (hb : b = true → σ.FlatFits S)
    (hfl : b = false → S.flatFns = false) {cl : Bool} {Γ : Id → Option Kind} {ps ps' : List Param}
    {body body' : Expr} {ks : List Kind} {k : Kind} {u : Bool}
    (h : Encodes N S Te cl Γ (.Lambda ps body) (.Lambda ps' body') (.fn ks k) u)
    (hQ : σ.FitsQ N S Te Te' ∨ anyE isQ (fun _ => false) body = false)
    (hL : anyE isLam (fun _ => false) body = false)
    (hC : S.lamTys Te (param_types ps) ks →
      (S.cmpArgs ks = true → ArgTyAt S N Te (.TupleType (param_types ps)) (.tuple ks)) →
      S.lamTys Te' (param_types ps) (ks.map σ.kind) ∧
        (S.cmpArgs (ks.map σ.kind) = true → ArgTyAt S N Te' (.TupleType (param_types ps)) (.tuple (ks.map σ.kind))))
    {Γ' : Id → Option Kind} (hΓ : ∀ x, Γ' x = (Γ x).map σ.kind) :
    Encodes N S Te' cl Γ' (.Lambda ps body) (.Lambda ps' body') (σ.kind (.fn ks k)) (u && b) := by
  cases h with
  | lambda hub hcb Γ0 hΓ0 hfree hfree' hp hbd hps hnb hty hlt =>
    rename_i cb ub
    rw [KSub.kind_fn]
    have hub' : S.flatFns = true ∨ (u && b) = true → (ub && b) = true := by
      intro h
      cases b with
      | false =>
        rcases h with h | h
        · rw [hfl rfl] at h; cases h
        · simp at h
      | true => simp only [Bool.and_true] at h ⊢; exact hub h
    refine .lambda (ub := ub && b) hub' hcb (Γ0.map fun p => (p.1, σ.kind p.2)) ?_ ?_ ?_ hp
      (hbd.subst hσ b hb hfl ⟨hQ, .inr hL⟩ ?_) hps hnb (hC hlt hty).2 (hC hlt hty).1
    · intro p hp
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
      rw [hΓ, hΓ0 q hq]; rfl
    · intro p hp
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
      exact hfree q hq
    · intro p hp
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
      exact hfree' q hq
    · intro x
      rw [← lookup_map_snd σ.kind, List.map_append, zip_map_snd]
  | primOp hp => cases hp

end

end Inox.Encoded
