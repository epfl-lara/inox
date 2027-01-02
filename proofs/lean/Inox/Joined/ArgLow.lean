/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.CollLow
public import Inox.Joined.LowKinds
public import Inox.Joined.OfTyAll
public import Inox.Joined.ExtFo
public import Inox.Joined.FnClo
public import Inox.Joined.SameTrV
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
# The arguments of function values

The kind of an argument of a function value (`valK`) carries the typing of its values, for every
type that `argL` accepts: scalars, wrapped type parameters, plain sorts, first-order sets and maps,
refinements and tuples of such. Values of such a type lowered to the same value of Logos, up to the order of
sets and maps, are of one class (`argL_csame`): function values answer them alike (`csame_apply`).
-/

namespace Inox.Joined

set_option linter.unusedSectionVars false
variable [Inox.Bridge.FunTyping]

open Inox.Semantics Inox.Bridge Inox.Lowered Logos
open Inox.Simplified (OfTy OfTys lookup_ctor_mem)
open Inox.Encoded (IsPrim)

/-! ## Applications of function values over datatypes -/

theorem ofTy_field {R : InputRead} {S : List Id} {A : Insts} {k : LK} {v : Value}
    (hS : ∀ s ∈ S, erase_all (A.targs s) = A.targs s)
    (h1 : ∀ i, k = .data i → i ∈ S → OfTy R.ctors R.sorts (.ADTType (A.sort i) (A.targs i)) v)
    (h3 : k = .int → ∃ n, v = .IntV n) (h4 : k = .bool → ∃ b, v = .BoolV b) :
    ∀ T, plainField S A T = true → k = fieldKindOfTy A.name T → OfTy R.ctors R.sorts T v := by
  intro T hp hk
  cases T with
  | IntegerType =>
    obtain ⟨n, rfl⟩ := h3 hk
    exact .int n
  | BooleanType =>
    obtain ⟨b, rfl⟩ := h4 hk
    exact .bool b
  | ADTType s args =>
    simp only [plainField, List.contains_iff_mem, Bool.and_eq_true, beq_iff_eq] at hp
    obtain ⟨⟨hm, hs⟩, ha⟩ := hp
    have ha := tysEqB_eq ha
    have he : erase_all args = args := by rw [ha]; exact hS _ hm
    simp only [fieldKindOfTy, he] at hk
    have := h1 _ hk hm
    rwa [hs, ← ha] at this
  | RefinementType x T p => exact .refine (ofTy_field hS h1 h3 h4 T hp hk)
  | _ => simp [plainField] at hp

/-- A value of the kind of a sort of `S` is of the type of the sort, the values of the kinds of
fields of the types `plainField S` are of those types, and a value of the kind of the integers is
an integer. -/
theorem ofTy_of_has {L : Link} {R : InputRead} {Cd : Vals} {S : List Id}
    (hS : S.all (plainSort R.ctors R.sorts S (L.ins R)) = true) {k : LK} {v : Value}
    (h : Has (L.sig R).kinds Cd k v) :
    (∀ i, k = .data i → i ∈ S → OfTy R.ctors R.sorts (.ADTType (L.srt i) (L.instTargs R i)) v) ∧
    (∀ fs : List Param, k = .tuple (fs.map (fieldKindOf L.nm)) →
      (∀ f T, .Param f T ∈ fs → plainField S (L.ins R) T = true) →
        ∃ vs, v = .TupleV vs ∧ OfTys R.ctors R.sorts fs vs) ∧
    (k = .int → ∃ n, v = .IntV n) := by
  have hSe : ∀ s ∈ S, erase_all ((L.ins R).targs s) = (L.ins R).targs s := fun s hs => by
    obtain ⟨_, _, _, _, _, he, _⟩ := plainSort_spec (List.all_eq_true.mp hS s hs)
    exact he
  induction h with
  | int n => exact ⟨fun _ h => (by cases h), fun _ h => (by cases h), fun _ => ⟨n, rfl⟩⟩
  | prim _ => exact ⟨fun _ h => (by cases h), fun _ h => (by cases h), fun h => (by cases h)⟩
  | any _ => exact ⟨fun _ h => (by cases h), fun _ h => (by cases h), fun h => (by cases h)⟩
  | bool _ => exact ⟨fun _ h => (by cases h), fun _ h => (by cases h), fun h => (by cases h)⟩
  | mset _ => exact ⟨fun _ h => (by cases h), fun _ h => (by cases h), fun h => (by cases h)⟩
  | mmap => exact ⟨fun _ h => (by cases h), fun _ h => (by cases h), fun h => (by cases h)⟩
  | bv _ => exact ⟨fun _ h => (by cases h), fun _ h => (by cases h), fun h => (by cases h)⟩
  | char _ => exact ⟨fun _ h => (by cases h), fun _ h => (by cases h), fun h => (by cases h)⟩
  | real _ => exact ⟨fun _ h => (by cases h), fun _ h => (by cases h), fun h => (by cases h)⟩
  | unit => exact ⟨fun _ h => (by cases h), fun _ h => (by cases h), fun h => (by cases h)⟩
  | sbv _ => exact ⟨fun _ h => (by cases h), fun _ h => (by cases h), fun h => (by cases h)⟩
  | fp _ _ => exact ⟨fun _ h => (by cases h), fun _ h => (by cases h), fun h => (by cases h)⟩
  | rm _ => exact ⟨fun _ h => (by cases h), fun _ h => (by cases h), fun h => (by cases h)⟩
  | str _ => exact ⟨fun _ h => (by cases h), fun _ h => (by cases h), fun h => (by cases h)⟩
  | tupd _ _ => exact ⟨fun _ h => (by cases h), fun _ h => (by cases h), fun h => (by cases h)⟩
  | truth _ _ => exact ⟨fun _ h => (by cases h), fun _ h => (by cases h), fun h => (by cases h)⟩
  | tupleNil =>
    refine ⟨fun _ h => (by cases h), fun fs h _ => ?_, fun h => (by cases h)⟩
    cases fs with
    | nil => exact ⟨[], rfl, .nil⟩
    | cons _ _ => simp at h
  | @tupleCons k ks v vs hv _ ih1 ihr =>
    refine ⟨fun _ h => (by cases h), fun fs h hp => ?_, fun h => (by cases h)⟩
    cases fs with
    | nil => simp at h
    | cons p fs =>
      simp only [List.map_cons, LK.tuple.injEq, List.cons.injEq] at h
      obtain ⟨hk, hks⟩ := h
      obtain ⟨ws, hws, hofs⟩ := ihr.2.1 fs (by rw [hks]) (fun f T hm => hp f T (by simp [hm]))
      cases hws
      obtain ⟨f, T⟩ := p
      have hpT := hp f T (by simp)
      refine ⟨v :: _, rfl, .cons ?_ hofs⟩
      exact ofTy_field (A := L.ins R) hSe ih1.1 ih1.2.2 (fun hb => by subst hb; cases hv; exact ⟨_, rfl⟩) T hpT hk
  | @data i c tps ks vs hc _ _ ih =>
    refine ⟨fun s0 hs0 hm => ?_, fun _ h => (by cases h), fun h => (by cases h)⟩
    cases hs0
    obtain ⟨fs, c0, hl, rfl, rfl⟩ : ∃ fs c0,
        lookup_ctor R.ctors c = .Ok (.Constructor c0 (L.srt i) fs) ∧
        tps = L.instTargs R i ∧ ks = (L.instFields R i fs).map (L.fieldKind R i) := by
      revert hc
      simp only [Link.sig, Link.ctorKinds]
      split
      · next c0 s fs hl =>
        split
        · next hi =>
          intro hc
          simp only [Option.some.injEq, Prod.mk.injEq] at hc
          obtain ⟨rfl, rfl⟩ := hc
          simp only [Bool.and_eq_true, beq_iff_eq] at hi
          refine ⟨fs, c0, ?_, (tysEqB_eq hi.2).symm, rfl⟩
          rw [hi.1.2]; exact hl
        · intro hc
          cases hc
      · intro hc
        cases hc
    obtain ⟨hmem, _, _, hk⟩ := Inox.Simplified.lookup_ctor_mem hl
    cases hk
    obtain ⟨tparams, inv, eq, hls, hlen, herase, hcs, -⟩ :=
      plainSort_spec (List.all_eq_true.mp hS i hm)
    rw [instFields_eq, instFieldsA_of hls] at ih
    have hfs := hcs _ _ _ hmem rfl
    simp only [List.all_eq_true] at hfs
    rw [fieldKinds_nfn L R (plainSort_rich (List.all_eq_true.mp hS i hm))
      (fun f T hm => nfn_of_plainField (hfs (.Param f T) hm))
      fun p hp => notRich_plain hS (by cases p; exact hfs _ hp)] at ih
    obtain ⟨ws, hws, hofs⟩ := ih.2.1 _ rfl (fun f T hm => hfs (.Param f T) hm)
    cases hws
    exact .adt hl hls hlen hofs herase
  | wrap _ => exact ⟨fun _ h => (by cases h), fun _ h => (by cases h), fun h => (by cases h)⟩
  | code _ => exact ⟨fun _ h => (by cases h), fun _ h => (by cases h), fun h => (by cases h)⟩
  | fn _ => exact ⟨fun _ h => (by cases h), fun _ h => (by cases h), fun h => (by cases h)⟩

theorem ofTys_params {cs : List Constructor} {ss : List ADTSort} (x : Id) :
    ∀ {Ts : List Ty} {vs : List Value}, OfTys cs ss (Ts.map (.Param x)) vs →
      List.Forall₂ (fun v T => OfTy cs ss T v) vs Ts
  | [], [], _ => .nil
  | _ :: _, _ :: _, .cons h hr => .cons h (ofTys_params x hr)

/-- The arguments of the kinds of parameters of the types `plainField S` are of those types. -/
theorem args_of_has {L : Link} {R : InputRead} {Cd : Vals} {S : List Id}
    (hS : S.all (plainSort R.ctors R.sorts S (L.ins R)) = true) {Ts : List Ty}
    {xs : List Value} (hTs : ∀ T ∈ Ts, plainField S (L.ins R) T = true)
    (h : Has (L.sig R).kinds Cd (.tuple (Ts.map (fieldKindOfTy L.nm))) (.TupleV xs)) :
    List.Forall₂ (fun x T => OfTy R.ctors R.sorts T x) xs Ts := by
  have he : Ts.map (fieldKindOfTy L.nm) = (Ts.map (Param.Param "")).map (fieldKindOf L.nm) := by
    simp [List.map_map, Function.comp_def, fieldKindOf]
  rw [he] at h
  obtain ⟨ws, hws, hofs⟩ := (ofTy_of_has hS h).2.1 _ rfl (fun f T hm => by
    obtain ⟨T', hT', he'⟩ := List.mem_map.mp hm
    cases he'
    exact hTs T hT')
  cases hws
  exact ofTys_params "" hofs

/-- A value without function values in it: a primitive value, or a construction of such
values. -/
inductive CloFree : Value → Prop where
  | prim {v : Value} (h : IsPrim v = true) : CloFree v
  | adt {c : Id} {tps : List Ty} {vs : List Value} (h : ∀ x ∈ vs, CloFree x) :
      CloFree (.ADTV c tps vs)
  | tuple {vs : List Value} (h : ∀ x ∈ vs, CloFree x) : CloFree (.TupleV vs)

/-- A datatype that `plainField S A` accepts is the sort of an instance of `S` at its type
arguments. -/
theorem plainField_adt {cs : List Constructor} {ss : List ADTSort} {S : List Id}
    {A : Insts} (hS : S.all (plainSort cs ss S A) = true) {s : Id} {Us : List Ty}
    (h : plainField S A (.ADTType s Us) = true) :
    ∃ i, s = A.sort i ∧ Us = A.targs i ∧ i ∈ S ∧ plainSort cs ss S A i = true := by
  simp only [plainField, Bool.and_eq_true, List.contains_iff_mem, beq_iff_eq] at h
  exact ⟨_, h.1.2.symm, tysEqB_eq h.2, h.1.1, List.all_eq_true.mp hS _ h.1.1⟩

mutual
/-- A value of a type of `plainField S A` has no function values in it. -/
theorem cloFree_plain {cs : List Constructor} {ss : List ADTSort} {S : List Id}
    {A : Insts} (hS : S.all (plainSort cs ss S A) = true) :
    ∀ {T : Ty} {v : Value}, OfTy cs ss T v → plainField S A T = true → CloFree v
  | _, _, .int _, _ => .prim rfl
  | _, _, .refine h, hp => cloFree_plain hS h (by simpa [plainField] using hp)
  | _, _, @OfTy.adt _ _ c s tps fs vs tparams inv eq hc hs _ hvs _ he, hp => by
    subst he
    obtain ⟨i, rfl, rfl, -, hps⟩ := plainField_adt hS hp
    obtain ⟨tparams', inv', eq', hls, -, -, hcs, -⟩ := plainSort_spec hps
    rw [hs] at hls
    cases hls
    exact .adt (cloFrees_plain hS hvs (hcs c _ fs (Inox.Simplified.lookup_ctor_mem hc).1 rfl))
  | _, _, .real _, hp | _, _, .bv _, hp | _, _, .tparam _ _, hp
  | _, _, .fn, hp | _, _, .pi, hp | _, _, .sigma _, hp | _, _, .set _ _ _, hp | _, _, .map _ _ _ _ _ _, hp => by simp [plainField] at hp
  | _, _, .bool _, _ | _, _, .char _, _ | _, _, .unit, _ => .prim rfl
/-- `cloFree_plain` of the fields. -/
theorem cloFrees_plain {cs : List Constructor} {ss : List ADTSort} {S : List Id}
    {A : Insts} (hS : S.all (plainSort cs ss S A) = true) :
    ∀ {fs : List Param} {vs : List Value}, OfTys cs ss fs vs →
      (fs.all fun | .Param _ T => plainField S A T) = true → ∀ x ∈ vs, CloFree x
  | _, _, .nil, _ => fun _ h => by simp at h
  | _, _, .cons h hr, hp =>
    have hp' : _ ∧ _ := by simpa only [List.all_cons, Bool.and_eq_true] using hp
    have h1 := cloFree_plain hS h hp'.1
    have h2 := cloFrees_plain hS hr hp'.2
    fun x hx => by
      rcases List.mem_cons.mp hx with rfl | hx
      exacts [h1, h2 x hx]
end

mutual
/-- A value of a type of `plainField S A` is of its erased type by `valTy`. -/
theorem valTy_plain {cs : List Constructor} {ss : List ADTSort} {S : List Id}
    {A : Insts} (hS : S.all (plainSort cs ss S A) = true) :
    ∀ {T : Ty} {v : Value}, OfTy cs ss T v → plainField S A T = true →
      valTy cs ss (erase T) v = true
  | _, _, .int _, _ => by simp [erase, valTy, baseV]
  | _, _, .bool _, _ => by simp [erase, valTy, baseV]
  | _, _, .refine h, hp => by
    rw [erase_refinement]; exact valTy_plain hS h (by simpa [plainField] using hp)
  | _, _, @OfTy.adt _ _ c s tps fs vs tparams inv eq hc hs _ hvs _ he, hp => by
    subst he
    obtain ⟨i, rfl, rfl, -, hps⟩ := plainField_adt hS hp
    obtain ⟨tparams', inv', eq', hls, hlen, herase, hcs, -⟩ := plainSort_spec hps
    rw [hs] at hls
    cases hls
    have hcm := (Inox.Simplified.lookup_ctor_mem hc).1
    have hfp := hcs c _ fs hcm rfl
    rw [erase_adt, herase, valTy]
    simp only [ctorTys, hc, hs, hlen, beq_self_eq_true, Bool.and_self, ite_true, Bool.and_eq_true]
    refine ⟨by cases A.targs i <;> simp, ?_⟩
    exact valTys_plain hS hvs hfp fs rfl fun f T hf => plainSort_erase hps hs hcm hf
  | _, _, .real _, hp | _, _, .bv _, hp | _, _, .tparam _ _, hp
  | _, _, .fn, hp | _, _, .pi, hp | _, _, .sigma _, hp | _, _, .set _ _ _, hp | _, _, .map _ _ _ _ _ _, hp
  | _, _, .char _, hp | _, _, .unit, hp | _, _, .fp _ _ _, hp | _, _, .rm _, hp
  | _, _, .str _, hp => by simp [plainField] at hp
/-- `valTy_plain` of the fields of a constructor. -/
theorem valTys_plain {cs : List Constructor} {ss : List ADTSort} {S : List Id}
    {A : Insts} (hS : S.all (plainSort cs ss S A) = true) {σ : List (Id × Ty)} :
    ∀ {gs : List Param} {vs : List Value}, OfTys cs ss gs vs →
      (gs.all fun | .Param _ T => plainField S A T) = true →
      ∀ fs : List Param, Inox.Simplified.substParams σ fs = gs →
      (∀ f T, Param.Param f T ∈ fs → erase (Inox.Simplified.substTy σ T) =
        erase (esubst (fun x => σ.lookup x) T)) →
      valTys cs ss (erase_all ((param_types fs).map (esubst fun x => σ.lookup x))) vs = true
  | _, _, .nil, _, fs, hfs, _ => by
    cases fs with
    | nil => simp [param_types, valTys]
    | cons f fs => obtain ⟨g, T0⟩ := f; simp [Inox.Simplified.substParams] at hfs
  | _, _, .cons h hr, hp, fs, hfs, he => by
    cases fs with
    | nil => simp [Inox.Simplified.substParams] at hfs
    | cons f fs =>
      obtain ⟨g, T0⟩ := f
      simp only [Inox.Simplified.substParams, List.cons.injEq, Param.Param.injEq] at hfs
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hfs
      simp only [List.all_cons, Bool.and_eq_true] at hp
      simp only [param_types, List.map_cons, erase_all_cons, valTys, Bool.and_eq_true]
      refine ⟨?_, valTys_plain hS hr hp.2 fs rfl fun f T hf => he f T (List.mem_cons_of_mem _ hf)⟩
      rw [← he g T0 List.mem_cons_self]
      exact valTy_plain hS h hp.1
end

/-- The equalities of the instances that `A.eqTyped` holds of, and those of their fields, have the types of the fields. -/
class EqsTyped (P : Program) (A : Insts) : Prop where
  cov : ∀ s, A.eqTyped s = true → EqCov P (.ADTType (A.sort s) (A.targs s))

instance {P : Program} : EqsTyped P {} := ⟨fun _ h => by cases h⟩

instance {L : Link} {R : InputRead} : EqsTyped R.program (L.ins R) := ⟨fun _ h => eqCovB_ok h⟩

mutual
/-- A value of a type of `plainField S A` whose equalities have the types of the fields (`EqCov`) is one of
type-checked closures of its erased type, of what is asked of its parts if this holds of any data value. -/
theorem tcva_plain {K : Ask} [∀ s tps c t xs, Asked (K (.ADTType s tps) (.ADTV c t xs))]
    {P : Program} {S : List Id} {A : Insts}
    (hS : S.all (plainSort (pCs P) (pSs P) S A) = true) :
    ∀ {T : Ty} {v : Value}, OfTy (pCs P) (pSs P) T v → plainField S A T = true → EqCov P (erase T) → TCVA K P (erase T) v
  | _, _, .int _, _, _ => by simp only [erase]; exact .base (by simp [baseV])
  | _, _, .bool _, _, _ => by simp only [erase]; exact .base (by simp [baseV])
  | _, _, .refine h, hp, hE => by
    rw [erase_refinement] at hE ⊢; exact tcva_plain hS h (by simpa [plainField] using hp) hE
  | _, _, @OfTy.adt _ _ c s tps fs vs tparams inv eq hc hs _ hvs _ he, hp, hE => by
    subst he
    obtain ⟨i, rfl, rfl, -, hps⟩ := plainField_adt hS hp
    obtain ⟨tparams', inv', eq', hls, hlen, herase, hcs, -⟩ := plainSort_spec hps
    rw [hs] at hls
    cases hls
    have hcm := (Inox.Simplified.lookup_ctor_mem hc).1
    rw [erase_adt, herase] at hE ⊢
    have hF : ctorTys (pCs P) (pSs P) (A.sort i) (A.targs i) c =
        some ((param_types fs).map (esubst fun x => (tparams.zip (A.targs i)).lookup x)) := by
      simp [ctorTys, hc, hs, hlen]
    exact .adt hF (tcvla_plain hS hvs (hcs c _ fs hcm rfl) fs rfl (fun f T hf => plainSort_erase hps hs hcm hf)
      (hE.fields hF)) (fun h => hE.eqEv hF h) rfl
  | _, _, .real _, hp, _ | _, _, .bv _, hp, _ | _, _, .tparam _ _, hp, _
  | _, _, .fn, hp, _ | _, _, .pi, hp, _ | _, _, .sigma _, hp, _ | _, _, .set _ _ _, hp, _ | _, _, .map _ _ _ _ _ _, hp, _
  | _, _, .char _, hp, _ | _, _, .unit, hp, _ | _, _, .fp _ _ _, hp, _ | _, _, .rm _, hp, _
  | _, _, .str _, hp, _ => by simp [plainField] at hp
/-- `tcva_plain` of the fields of a constructor. -/
theorem tcvla_plain {K : Ask} [∀ s tps c t xs, Asked (K (.ADTType s tps) (.ADTV c t xs))]
    {P : Program} {S : List Id} {A : Insts}
    (hS : S.all (plainSort (pCs P) (pSs P) S A) = true) {σ : List (Id × Ty)} :
    ∀ {gs : List Param} {vs : List Value}, OfTys (pCs P) (pSs P) gs vs →
      (gs.all fun | .Param _ T => plainField S A T) = true →
      ∀ fs : List Param, Inox.Simplified.substParams σ fs = gs →
      (∀ f T, Param.Param f T ∈ fs → erase (Inox.Simplified.substTy σ T) =
        erase (esubst (fun x => σ.lookup x) T)) →
      (∀ F ∈ erase_all ((param_types fs).map (esubst fun x => σ.lookup x)), EqCov P F) →
      TCVLA K P (erase_all ((param_types fs).map (esubst fun x => σ.lookup x))) vs
  | _, _, .nil, _, fs, hfs, _, _ => by
    cases fs with
    | nil => exact .nil
    | cons f fs => obtain ⟨g, T0⟩ := f; simp [Inox.Simplified.substParams] at hfs
  | _, _, .cons h hr, hp, fs, hfs, he, hE => by
    cases fs with
    | nil => simp [Inox.Simplified.substParams] at hfs
    | cons f fs =>
      obtain ⟨g, T0⟩ := f
      simp only [Inox.Simplified.substParams, List.cons.injEq, Param.Param.injEq] at hfs
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hfs
      simp only [List.all_cons, Bool.and_eq_true] at hp
      simp only [param_types, List.map_cons, erase_all_cons, List.forall_mem_cons] at hE ⊢
      refine .cons ?_ (tcvla_plain hS hr hp.2 fs rfl (fun f T hf => he f T (List.mem_cons_of_mem _ hf)) hE.2)
      rw [← he g T0 List.mem_cons_self] at hE ⊢
      exact tcva_plain hS h hp.1 hE.1
end

/-- A value of a type of `plainField S A` is a value of its erased type (`TCV`). -/
theorem tcv_plain {O : Oracle} {P : Program} {S : List Id} {A : Insts}
    (hS : S.all (plainSort (pCs P) (pSs P) S A) = true) {T : Ty} {v : Value}
    (h : OfTy (pCs P) (pSs P) T v) (hp : plainField S A T = true) (hE : EqCov P (erase T)) : TCV O P (erase T) v :=
  tcva_plain hS h hp hE

/-- `EqCov` of a datatype that `plainField S A` holds of, where `A.eqTyped` holds of its instance. -/
theorem eqCov_plain {P : Program} {S : List Id} {A : Insts} [EqsTyped P A]
    (hS : S.all (plainSort (pCs P) (pSs P) S A) = true) {s : Id} {Us : List Ty}
    (hp : plainField S A (.ADTType s Us) = true) (he : A.eqTyped (A.name s Us) = true) :
    EqCov P (erase (.ADTType s Us)) := by
  obtain ⟨i, h1, h2, h3, hps⟩ := plainField_adt hS hp
  obtain ⟨_, _, _, _, _, herase, _, hnm⟩ := plainSort_spec hps
  subst h1 h2
  rw [hnm] at he
  rw [erase_adt, herase]
  exact EqsTyped.cov i he

theorem ofTys_of_forall {cs : List Constructor} {ss : List ADTSort} :
    ∀ {vs : List Value} {Ts : List Ty}, List.Forall₂ (fun x T => OfTy cs ss T x) vs Ts →
      OfTys cs ss (Ts.map (Param.Param "")) vs
  | [], [], .nil => .nil
  | _ :: _, _ :: _, .cons h hs => .cons h (ofTys_of_forall hs)

/-- Values without function values and collections are of `FoV`. -/
theorem foV_of_cloFree {v : Value} (h : CloFree v) : FoV v := by
  induction h with
  | prim hp => exact .prim hp
  | adt _ ih => exact .adt ih
  | tuple _ ih => exact .tuple ih

theorem noColls_iff : ∀ {vs : List Value}, NoColls vs ↔ ∀ x ∈ vs, NoColl x
  | [] => by simp [NoColls]
  | _ :: vs => by simp [NoColls, noColls_iff (vs := vs)]

theorem noColl_of_cloFree {v : Value} (h : CloFree v) : NoColl v := by
  induction h with
  | @prim w hp => cases w <;> simp_all [IsPrim, NoColl]
  | adt _ ih => simp only [NoColl]; exact noColls_iff.mpr ih
  | tuple _ ih => simp only [NoColl]; exact noColls_iff.mpr ih

theorem has_tuple_inv {T : Id → List Ty → Option (Id × List LK)} {Cd : Vals}
    {ks : List LK} {v : Value} (h : Has T Cd (.tuple ks) v) : ∃ vs, v = .TupleV vs := by
  cases h <;> exact ⟨_, rfl⟩

/-- The instances `ds` whose values are elements of sets and maps are named as those of `A`, and
those without type arguments by their sorts. -/
structure DsIn (ds A : Insts) : Prop where
  nm : ds.name = A.name
  nil : ∀ s, ds s = true → ds.name s [] = s

/-- The datatypes `ds.rich` whose values are lowered along the types of their fields: the values of
their kinds are of their types, and those of first-order types (`fo`) are values of the types without
refinements and are first-order. `E` holds of their instances. -/
structure RichIn (ds : Insts) (cs : List Constructor) (ss : List ADTSort)
    (T : Id → List Ty → Option (Id × List LK)) (E : Id → Bool) (fo : Ty → Bool) : Prop where
  of : ∀ s Us, ds.rich s Us = true → ∀ (Cd : Vals) x,
    Has T Cd (.data (ds.name s (erase_all Us))) x → OfTy cs ss (.ADTType s Us) x
  val : ∀ s Us, ds.rich s Us = true → fo (.ADTType s Us) = true → ∀ x,
    OfTy cs ss (.ADTType s Us) x → valTy cs ss (erase (.ADTType s Us)) x = true ∧ FoV x
  el : ∀ s Us, ds.rich s Us = true → E (ds.name s (erase_all Us)) = true

theorem dsIn_link (L : Link) (R : InputRead) : DsIn (L.ds R) (L.ins R) :=
  ⟨rfl, fun _ h => (elemData_spec h).1.2.2.1⟩

theorem plainSorts_erased {cs : List Constructor} {ss : List ADTSort} {S : List Id} {A : Insts}
    (hS : S.all (plainSort cs ss S A) = true) :
    ∀ i, S.contains i = true → erase_all (A.targs i) = A.targs i := fun i hi => by
  obtain ⟨_, _, _, _, _, h, -⟩ :=
    plainSort_spec (List.all_eq_true.mp hS i (List.contains_iff_mem.mp hi))
  exact h

/-! ## Arguments without function values

The types that `argL` accepts: the kind of such a type (`valK`) carries the typing of its values, they
hold no function values, and values of the same normal form are related at the erased type. -/

section Args

variable {τ : List (Id × Id)} {ds : Insts}

theorem primEl_ek : ∀ {E : Ty}, primElTy E = true →
    ∃ p : PK, ekOf τ ds E = some p.lk ∧ p.ty = erase E
  | .RefinementType _ T _, h => by
    simp only [primElTy] at h
    simp only [erase_refinement, ekOf]
    exact primEl_ek (E := T) h
  | .BVType sg w, h => ⟨.bv sg w, by cases sg <;> simp_all [primElTy, ekOf, PK.ty, PK.lk, erase]⟩
  | .IntegerType, _ => ⟨.int, by simp [ekOf, PK.ty, PK.lk, erase]⟩
  | .BooleanType, _ => ⟨.bool, by simp [ekOf, PK.ty, PK.lk, erase]⟩
  | .RealType, _ => ⟨.real, by simp [ekOf, PK.ty, PK.lk, erase]⟩
  | .StringType, _ => ⟨.str, by simp [ekOf, PK.ty, PK.lk, erase]⟩
  | .UnitType, h | .CharType, h | .FPType _ _, h | .RoundingModeType, h | .TypeParameter _, h
  | .TupleType _, h | .SetType _, h | .BagType _, h | .MapType _ _, h | .FunctionType _ _, h
  | .ADTType _ _, h | .PropType, h | .PiType _ _, h | .SigmaType _ _, h => by
    simp [primElTy] at h

/-- Values of a type of `primElTy` are primitive values of it. -/
theorem primEl_val {cs : List Constructor} {ss : List ADTSort} : ∀ {E : Ty}, primElTy E = true →
    ∀ {v : Value}, OfTy cs ss E v →
      valTy cs ss (erase E) v = true ∧ IsPrim v = true ∧ Inox.Simplified.eqPrim v = true
  | .RefinementType _ T _, h, v, hv => by
    simp only [primElTy] at h
    rw [erase_refinement]
    cases hv with
    | refine hv => exact primEl_val h hv
  | .IntegerType, h, v, hv | .BooleanType, h, v, hv | .RealType, h, v, hv | .StringType, h, v, hv
  | .BVType _ _, h, v, hv => by
    have hvr := vr_of_ofTy hv
    cases hv; simp_all [primElTy, erase, valTy, baseV, IsPrim, Inox.Simplified.eqPrim]
  | .UnitType, h, _, _ | .CharType, h, _, _ | .FPType _ _, h, _, _ | .RoundingModeType, h, _, _
  | .TypeParameter _, h, _, _ | .TupleType _, h, _, _ | .SetType _, h, _, _ | .BagType _, h, _, _
  | .MapType _ _, h, _, _ | .FunctionType _ _, h, _, _ | .ADTType _ _, h, _, _ | .PropType, h, _, _
  | .PiType _ _, h, _, _ | .SigmaType _ _, h, _, _ => by simp [primElTy] at h

/-- The elements of a type of `primElTy` are of a first-order type. -/
theorem primEl_fo {ss : List ADTSort} {E : List Id} : ∀ {U : Ty}, primElTy U = true →
    foTy ss E (erase U) = true
  | .RefinementType _ T _, h => by
    simp only [primElTy] at h; rw [erase_refinement]; exact primEl_fo h
  | .IntegerType, _ | .BooleanType, _ | .RealType, _ | .StringType, _ => by simp [erase, foTy]
  | .BVType _ _, h => by simp_all [primElTy, erase, foTy]
  | .UnitType, h | .CharType, h | .FPType _ _, h | .RoundingModeType, h | .TypeParameter _, h
  | .TupleType _, h | .SetType _, h | .BagType _, h | .MapType _ _, h | .FunctionType _ _, h
  | .ADTType _ _, h | .PropType, h | .PiType _ _, h | .SigmaType _ _, h => by
    simp [primElTy] at h

/-- The values of a dependent tuple type are those of the tuple type of its components. -/
theorem ofTy_sigma {cs : List Constructor} {ss : List ADTSort} {ps : List Param} {U : Ty}
    {xs : List Value} : OfTy cs ss (.SigmaType ps U) (.TupleV xs) ↔
      List.Forall₂ (fun x T => OfTy cs ss T x) xs (param_types ps ++ [U]) := by
  have key : ∀ {fs : List Param} {xs : List Value}, OfTys cs ss fs xs ↔
      List.Forall₂ (fun x T => OfTy cs ss T x) xs (param_types fs) := by
    intro fs
    induction fs with
    | nil =>
      intro xs
      constructor
      · intro h; cases h; exact .nil
      · intro h; cases h; exact .nil
    | cons f fs ih =>
      intro xs
      cases f with
      | Param x T =>
      simp only [param_types]
      constructor
      · intro h; cases h with | cons h hr => exact .cons h (ih.mp hr)
      · intro h; cases h with | cons h hr => exact .cons h (ih.mpr hr)
  have hp : param_types (ps ++ [.Param "" U]) = param_types ps ++ [U] := by
    induction ps with
    | nil => rfl
    | cons p ps ih => cases p; simp only [List.cons_append, param_types, ih]
  constructor
  · intro h; cases h with | sigma h => exact hp ▸ key.mp h
  · intro h; exact .sigma (key.mpr (hp ▸ h))

/-- The kind of the elements of a set is the kind of their type, where they have one. -/
theorem valK_of_ek (hd : ∀ s, ds s = true → ds.name s [] = s) {A : Ty} {e : LK} (h : ekOf τ ds A = some e) : valK τ ds A = e := by
  suffices hs : ∀ n, (∀ A e, sizeOf A < n → ekOf τ ds A = some e → valK τ ds A = e) from
    hs _ A e (Nat.lt_succ_self _) h
  clear h A e
  intro n
  induction n with
  | zero => intro A e h; omega
  | succ n ih =>
    have hs : ∀ (As : List Ty) (es : List LK), (∀ A ∈ As, sizeOf A < n) →
        ekOfs τ ds As = some es → valKs τ ds As = es := by
      intro As
      induction As with
      | nil => intro es _ h; cases h; rfl
      | cons A As ihA =>
        intro es hn h
        simp only [ekOfs] at h
        split at h <;> cases h
        next h1 h2 =>
        simp only [valKs, ih A _ (hn A (by simp)) h1,
          ihA _ (fun B hB => hn B (List.mem_cons_of_mem _ hB)) h2]
    intro A e hn h
    cases A with
    | TupleType As =>
      simp only [ekOf, Option.map_eq_some_iff] at h
      obtain ⟨es, h, rfl⟩ := h
      simp only [valK, hs As es (fun B hB => by
        have := List.sizeOf_lt_of_mem hB; simp only [Ty.TupleType.sizeOf_spec] at hn; omega) h]
    | RefinementType x A p =>
      simp only [ekOf] at h
      simp only [valK]
      exact ih A e (by simp only [Ty.RefinementType.sizeOf_spec] at hn; omega) h
    | SigmaType ps U =>
      rw [ekOf_sigma] at h
      obtain ⟨es, h', rfl⟩ := Option.map_eq_some_iff.mp h
      rw [valK_sigma, hs (param_types ps ++ [U]) es (fun B hB => by
        have := List.sizeOf_lt_of_mem hB
        have := sizeOf_sigma U ps
        omega) h']
    | SetType A => simp only [valK, h, Option.getD_some]
    | MapType A B => simp only [valK, h, Option.getD_some]
    | TypeParameter a =>
      simp only [ekOf, Option.map_eq_some_iff] at h
      obtain ⟨c, h, rfl⟩ := h
      simp only [valK, h]
    | ADTType s As =>
      simp only [ekOf] at h
      split at h
      · cases h; rfl
      · split at h <;> cases h
        next hs =>
        simp only [Bool.and_eq_true, List.isEmpty_iff] at hs
        obtain ⟨rfl, hs⟩ := hs
        simp only [valK, erase_all, hd s hs]
    | BVType s w =>
      simp only [ekOf] at h
      split at h <;> cases h
      rfl
    | FPType a b =>
      simp only [ekOf] at h
      split at h <;> cases h
      rfl
    | _ => first | (simp only [ekOf, reduceCtorEq] at h; done) | (cases h; rfl)

variable {S : List Id} {fo : Ty → Bool} {E : Id → Bool}

mutual
/-- A value of the kind of a type of `argL` is of the type. -/
theorem argL_ofTy {L : Link} {R : InputRead} {Cd : Vals}
    (hds : DsIn ds (L.ins R)) (hR : RichIn ds R.ctors R.sorts (L.sig R).kinds E fo)
    (hS : S.all (plainSort R.ctors R.sorts S (L.ins R)) = true) :
    ∀ {T : Ty}, argL S (L.ins R) τ ds fo T = true → ∀ {x : Value},
      Has (L.sig R).kinds Cd (valK τ ds T) x → OfTy R.ctors R.sorts T x
  | .IntegerType, _, x, h => by cases h; exact .int _
  | .BooleanType, _, x, h => by cases h; exact .bool _
  | .UnitType, _, x, h => by cases h; exact .unit
  | .CharType, _, x, h => by cases h with | char h => exact .char h
  | .RealType, _, x, h => by cases h with | real h => exact .real (rat_of_canon h.1 h.2)
  | .StringType, _, x, h => by cases h with | str h => exact .str h
  | .BVType sg w, _, x, h => by
    cases sg
    · cases h with | bv h => exact .bv h
    · cases h with | sbv h => exact .bv h
  | .FPType e s, ha, x, h => by
    simp only [argL, Bool.and_eq_true, decide_eq_true_eq] at ha
    cases h with | fp h hc => exact .fp h hc ha
  | .RoundingModeType, _, x, h => by cases h with | rm m => exact .rm m
  | .TypeParameter a, ha, x, h => by
    simp only [argL, Option.isSome_iff_exists] at ha
    obtain ⟨c, hc⟩ := ha
    simp only [valK, hc] at h
    cases h; exact .tparam _ _
  | .ADTType s Us, ha, x, h => by
    simp only [argL, Bool.or_eq_true] at ha
    rcases ha with ha | ha
    swap
    · exact hR.of s Us (Bool.and_eq_true_iff.mp ha).1 Cd x (by simpa only [valK] using h)
    have := args_of_has (L := L) (Cd := Cd) hS (Ts := [.ADTType s Us]) (xs := [x]) (fun U hU => by
      simp only [List.mem_singleton] at hU; subst hU
      simpa only [plainField] using (Bool.and_eq_true_iff.mp ha).1)
      (.tupleCons (by simpa only [valK, fieldKindOfTy, hds.nm, Link.ins] using h) .tupleNil)
    cases this with
    | cons h _ => exact h
  | .RefinementType _ T _, ha, x, h => by
    simp only [argL] at ha
    simp only [valK] at h
    exact .refine (argL_ofTy hds hR hS ha h)
  | .TupleType Ts, ha, x, h => by
    simp only [argL] at ha
    simp only [valK] at h
    obtain ⟨vs, rfl⟩ := has_tuple_inv h
    exact .tuple (ofTys_of_forall (argLs_ofTys hds hR hS ha h))
  | .SigmaType ps U, ha, x, h => by
    rw [valK_sigma] at h
    obtain ⟨vs, rfl⟩ := has_tuple_inv h
    exact ofTy_sigma.mpr (argLs_ofTys hds hR hS (argL_sigma ha) h)
  | .SetType E, ha, x, h => by
    simp only [argL, Bool.and_eq_true, Option.isSome_iff_exists] at ha
    obtain ⟨⟨⟨e, he⟩, -⟩, ha⟩ := ha
    simp only [valK, ekOf, he, Option.map_some, Option.getD_some] at h
    cases h with
    | mset hx hA hn =>
      exact .set (fun x hm => argL_ofTy hds hR hS ha (by rw [valK_of_ek hds.nil he]; exact hx x hm)) (hA _ rfl)
        (nodup_of_distinct hn)
  | .MapType A B, ha, x, h => by
    simp only [argL, Bool.and_eq_true, Option.isSome_iff_exists] at ha
    obtain ⟨⟨⟨⟨⟨⟨k, hk'⟩, w, hw'⟩, hc⟩, -⟩, h1⟩, h2⟩ := ha
    simp only [valK, ekOf, hk', hw', hc, Option.getD_some] at h
    cases h with
    | mmap hk hw hd hA hB hn =>
      exact .map (fun a b hm => argL_ofTy hds hR hS h1 (by rw [valK_of_ek hds.nil hk']; exact hk a b hm))
        (fun a b hm => argL_ofTy hds hR hS h2 (by rw [valK_of_ek hds.nil hw']; exact hw a b hm))
        (argL_ofTy hds hR hS h2 (by rw [valK_of_ek hds.nil hw']; exact hd)) (hA _ rfl) (hB _ rfl)
        (nodup_of_distinct (by simpa only [entryKeys, map_keys_eq] using hn))
  | .BagType _, ha, _, _ | .FunctionType _ _, ha, _, _ | .PropType, ha, _, _
  | .PiType _ _, ha, _, _ => by simp [argL] at ha
termination_by T => 2 * sizeOf T
decreasing_by all_goals sigma_dec
/-- `argL_ofTy` position by position. -/
theorem argLs_ofTys {L : Link} {R : InputRead} {Cd : Vals}
    (hds : DsIn ds (L.ins R)) (hR : RichIn ds R.ctors R.sorts (L.sig R).kinds E fo)
    (hS : S.all (plainSort R.ctors R.sorts S (L.ins R)) = true) :
    ∀ {Ts : List Ty}, argLs S (L.ins R) τ ds fo Ts = true → ∀ {xs : List Value},
      Has (L.sig R).kinds Cd (.tuple (valKs τ ds Ts)) (.TupleV xs) →
      List.Forall₂ (fun x T => OfTy R.ctors R.sorts T x) xs Ts
  | [], _, [], _ => .nil
  | [], _, _ :: _, h => by cases h
  | T :: Ts, ha, xs, h => by
    simp only [argLs, Bool.and_eq_true] at ha
    simp only [valKs] at h
    cases h with
    | tupleCons h1 hr => exact .cons (argL_ofTy hds hR hS ha.1 h1) (argLs_ofTys hds hR hS ha.2 hr)
termination_by Ts => 2 * sizeOf Ts - 1
decreasing_by all_goals sigma_dec
end

mutual
/-- The kind of a type of `argL` is first-order, where datatypes of the plain sorts, and those of
`ds.rich`, are of `E`. -/
theorem argL_foK {A : Insts} (hds : DsIn ds A)
    (hE : ∀ i, S.contains i = true → E i = true)
    (hR : ∀ s Us, ds.rich s Us = true → E (ds.name s (erase_all Us)) = true)
    (hSe : ∀ i, S.contains i = true → erase_all (A.targs i) = A.targs i) : ∀ {T : Ty}, argL S A τ ds fo T = true →
    foK E (valK τ ds T) = true
  | .IntegerType, _ | .BooleanType, _ | .UnitType, _ | .CharType, _ | .RealType, _ | .StringType, _
  | .FPType _ _, _ | .RoundingModeType, _ => rfl
  | .ADTType s Us, h => by
    simp only [argL, Bool.or_eq_true, Bool.and_eq_true] at h
    simp only [valK, foK]
    rcases h with h | h
    · have hU : erase_all Us = Us := by rw [tysEqB_eq h.1.2]; exact hSe _ h.1.1.1
      rw [hds.nm, hU]; exact hE _ h.1.1.1
    · exact hR s Us h.1
  | .BVType sg w, _ => by cases sg <;> rfl
  | .TypeParameter a, h => by
    simp only [argL, Option.isSome_iff_exists] at h
    obtain ⟨c, h⟩ := h
    simp only [valK, h, foK]
  | .RefinementType _ T _, h => by simp only [argL] at h; simp only [valK]; exact argL_foK hds hE hR hSe h
  | .TupleType Ts, h => by
    simp only [argL] at h; simp only [valK, foK]; exact argLs_foKs hds hE hR hSe h
  | .SigmaType ps U, h => by rw [valK_sigma, foK]; exact argLs_foKs hds hE hR hSe (argL_sigma h)
  | .SetType E, h => by
    simp only [argL, Bool.and_eq_true, Option.isSome_iff_exists] at h
    obtain ⟨⟨⟨e, he⟩, -⟩, h⟩ := h
    have := argL_foK hds hE hR hSe h
    rw [valK_of_ek hds.nil he] at this
    simpa only [valK, ekOf, he, Option.map_some, Option.getD_some, foK] using this
  | .MapType E F, h => by
    simp only [argL, Bool.and_eq_true, Option.isSome_iff_exists] at h
    obtain ⟨⟨⟨⟨⟨⟨k, hk⟩, w, hw⟩, hc⟩, -⟩, h1⟩, h2⟩ := h
    have h1 := argL_foK hds hE hR hSe h1
    have h2 := argL_foK hds hE hR hSe h2
    rw [valK_of_ek hds.nil hk] at h1
    rw [valK_of_ek hds.nil hw] at h2
    simp only [valK, ekOf, hk, hw, hc, Option.getD_some, foK, h1, h2, Option.any_some, Bool.and_self]
  | .BagType _, h | .FunctionType _ _, h | .PropType, h | .PiType _ _, h => by simp [argL] at h
termination_by T => 2 * sizeOf T
decreasing_by all_goals sigma_dec
/-- `argL_foK` of each type. -/
theorem argLs_foKs {A : Insts} (hds : DsIn ds A)
    (hE : ∀ i, S.contains i = true → E i = true)
    (hR : ∀ s Us, ds.rich s Us = true → E (ds.name s (erase_all Us)) = true)
    (hSe : ∀ i, S.contains i = true → erase_all (A.targs i) = A.targs i) : ∀ {Ts : List Ty}, argLs S A τ ds fo Ts = true →
    foKs E (valKs τ ds Ts) = true
  | [], _ => rfl
  | T :: Ts, h => by
    simp only [argLs, Bool.and_eq_true] at h
    simp only [valKs, foKs, Bool.and_eq_true]
    exact ⟨argL_foK hds hE hR hSe h.1, argLs_foKs hds hE hR hSe h.2⟩
termination_by Ts => 2 * sizeOf Ts - 1
decreasing_by all_goals sigma_dec
end

mutual
/-- The kinds of first-order values have no function values. -/
theorem noFn_foK {E : Id → Bool} : ∀ {k : LK}, foK E k = true → k.noFn = true
  | .tuple _, h | .tupd _ _, h => by
    simp only [foK] at h; simp only [LK.noFn]; exact noFns_foKs h
  | .mset _ _, h => by simp only [foK] at h; simp only [LK.noFn]; exact noFn_foK h
  | .mmap _ _ _ _, h => by
    simp only [foK, Bool.and_eq_true] at h
    simp only [LK.noFn, noFn_foK h.1.1, noFn_foK h.2, Bool.and_self]
  | .int, _ | .bool, _ | .real, _ | .bv _ _, _ | .prim, _ | .str, _ | .char, _ | .unit, _
  | .wrap _, _ | .sbv _, _ | .fp _ _, _ | .rm, _ | .data _, _ => by simp only [LK.noFn]
  | .any, h | .code _, h | .fn _ _, h | .truth, h => by simp [foK] at h
/-- `noFn_foK` of each kind. -/
theorem noFns_foKs {E : Id → Bool} : ∀ {ks : List LK}, foKs E ks = true → LK.noFns ks = true
  | [], _ => rfl
  | _ :: _, h => by
    simp only [foKs, Bool.and_eq_true] at h
    simp only [LK.noFns, noFn_foK h.1, noFns_foKs h.2, Bool.and_self]
end

mutual
/-- A value of a type of `argL` is a value of its erased type by `valTy`, without function
values. -/
theorem argL_val {A : Insts} {cs : List Constructor} {ss : List ADTSort}
    {Tk : Id → List Ty → Option (Id × List LK)} (hR : RichIn ds cs ss Tk E fo)
    (hS : S.all (plainSort cs ss S A) = true) : ∀ (T : Ty), argL S A τ ds fo T = true →
    ∀ {x : Value}, OfTy cs ss T x → valTy cs ss (erase T) x = true ∧ FoV x
  | .RefinementType _ T _, h, x, hx => by
    simp only [argL] at h
    cases hx with
    | refine hx => rw [erase_refinement]; exact argL_val hR hS T h hx
  | .ADTType s Us, h, x, hx => by
    simp only [argL, Bool.or_eq_true] at h
    rcases h with h | h
    swap
    · exact hR.val s Us (Bool.and_eq_true_iff.mp h).1 (Bool.and_eq_true_iff.mp h).2 x hx
    obtain ⟨h, he⟩ := Bool.and_eq_true_iff.mp h
    have hp : plainField S A (.ADTType s Us) = true := by simpa only [plainField] using h
    exact ⟨valTy_plain hS hx hp, foV_of_cloFree (cloFree_plain hS hx hp)⟩
  | .TupleType Ts, h, x, hx => by
    simp only [argL] at h
    cases hx with
    | tuple hx =>
    have := argLs_vals hR hS Ts h (forall_of_ofTys hx)
    simp only [erase, valTy]
    exact ⟨this.1, .tuple this.2⟩
  | .SigmaType ps U, h, x, hx => by
    obtain ⟨xs, rfl⟩ : ∃ xs, x = .TupleV xs := by cases hx; exact ⟨_, rfl⟩
    have := argLs_vals hR hS _ (argL_sigma h) (ofTy_sigma.mp hx)
    rw [erase_sigma]
    simp only [valTy]
    exact ⟨this.1, .tuple this.2⟩
  | .SetType U, h, x, hx => by
    simp only [argL, Bool.and_eq_true] at h
    cases hx with
    | @set _ t xs hx hA hn =>
    have hp := fun x hm => argL_val hR hS U h.2 (hx x hm)
    refine ⟨?_, .set fun x hm => (hp x hm).2⟩
    simp only [erase, valTy, Bool.and_eq_true]
    exact ⟨valAll_iff.mpr fun x hm => (hp x hm).1,
      storedOk_iff.mpr ⟨hA.trans (erase_erase U).symm, prims_distinct_ofTy hx hn⟩⟩
  | .MapType U V, h, x, hx => by
    simp only [argL, Bool.and_eq_true] at h
    cases hx with
    | @map _ _ A' B' es d hk hw hd hA hB hn =>
    have hpk := fun a b hm => argL_val hR hS U h.1.2 (hk a b hm)
    have hpw := fun a b hm => argL_val hR hS V h.2 (hw a b hm)
    have hpd := argL_val hR hS V h.2 hd
    refine ⟨?_, .map hpd.2 (fun a b hm => (hpk a b hm).2) fun a b hm => (hpw a b hm).2⟩
    simp only [erase, valTy, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨⟨⟨valMap_iff.mpr fun e he => ?_, hpd.1⟩,
      storedOk_iff.mpr ⟨hA.trans (erase_erase U).symm, prims_distinct_ofTy (cs := cs) (ss := ss) (T := U) (fun k hm => ?_) hn⟩⟩,
      by simpa only [erase_erase] using hB⟩
    · obtain ⟨a, b⟩ := e; exact ⟨(hpk a b he).1, (hpw a b he).1⟩
    · obtain ⟨w, hm⟩ := mem_keys.mp hm; exact hk k w hm
  | .IntegerType, h, x, hx | .BooleanType, h, x, hx | .UnitType, h, x, hx | .CharType, h, x, hx
  | .RealType, h, x, hx | .StringType, h, x, hx | .FPType _ _, h, x, hx
  | .RoundingModeType, h, x, hx | .BVType _ _, h, x, hx | .TypeParameter _, h, x, hx => by
    have hvr := vr_of_ofTy hx
    cases hx; exact ⟨by simp_all [erase, valTy, baseV], .prim rfl⟩
  | .BagType _, h, _, _ | .FunctionType _ _, h, _, _ | .PropType, h, _, _
  | .PiType _ _, h, _, _ => by simp [argL] at h
termination_by T => 2 * sizeOf T
decreasing_by all_goals sigma_dec
/-- `argL_val` position by position. -/
theorem argLs_vals {A : Insts} {cs : List Constructor} {ss : List ADTSort}
    {Tk : Id → List Ty → Option (Id × List LK)} (hR : RichIn ds cs ss Tk E fo)
    (hS : S.all (plainSort cs ss S A) = true) : ∀ (Ts : List Ty), argLs S A τ ds fo Ts = true →
    ∀ {xs : List Value}, List.Forall₂ (fun x T => OfTy cs ss T x) xs Ts →
      valTys cs ss (erase_all Ts) xs = true ∧ ∀ x ∈ xs, FoV x
  | [], _, _, .nil => by simp [erase_all, valTys]
  | T :: Ts, h, _, .cons h1 hr => by
    simp only [argLs, Bool.and_eq_true] at h
    have a := argL_val hR hS T h.1 h1
    have b := argLs_vals hR hS Ts h.2 hr
    simp only [erase_all, valTys, a.1, b.1, Bool.and_self, true_and]
    exact fun x hx => by
      rcases List.mem_cons.mp hx with rfl | hx
      exacts [a.2, b.2 x hx]
termination_by Ts => 2 * sizeOf Ts - 1
decreasing_by all_goals sigma_dec
end

/-- A type of `argL` that is no tuple, sort or refinement is first-order without its
refinements. -/
theorem argL_fo {A : Insts} {P : Program} (hfo : ∀ T, fo T = true → FoTy P (erase T))
    {T : Ty} (h : argL S A τ ds fo T = true) (h1 : ∀ s Us, T ≠ .ADTType s Us)
    (h2 : ∀ Ts, T ≠ .TupleType Ts) (h3 : ∀ x U p, T ≠ .RefinementType x U p)
    (h4 : ∀ ps U, T ≠ .SigmaType ps U) : FoTy P (erase T) := by
  cases T with
  | SigmaType ps U => exact absurd rfl (h4 _ _)
  | ADTType s Us => exact absurd rfl (h1 _ _)
  | TupleType Ts => exact absurd rfl (h2 _)
  | RefinementType x U p => exact absurd rfl (h3 _ _ _)
  | SetType U => simp only [argL, Bool.and_eq_true] at h; exact hfo _ h.1.2
  | MapType U V => simp only [argL, Bool.and_eq_true] at h; exact hfo _ h.1.1.2
  | _ => first | (simp [erase, FoTy, foTy]; done) | simp [argL] at h

mutual
/-- A value of a type of `argL` is a value of its erased type (`TCVA`), without function values, where the
sets and the maps that it consists of are as `A'` asks. -/
theorem argL_tcva {A' : Ask} {C : List Value → Prop} [AskColl A' C] {P : Program}
    {A : Insts}
    {Tk : Id → List Ty → Option (Id × List LK)} (hR : RichIn ds (pCs P) (pSs P) Tk E fo)
    [EqsTyped P A] (hS : S.all (plainSort (pCs P) (pSs P) S A) = true)
    (hfo : ∀ T, fo T = true → FoTy P (erase T)) : ∀ (T : Ty), argL S A τ ds fo T = true →
    ∀ {x : Value}, OfTy (pCs P) (pSs P) T x → HasColls C x → TCVA A' P (erase T) x ∧ FoV x
  | .RefinementType _ T _, h, x, hx, hC => by
    simp only [argL] at h
    cases hx with
    | refine hx => rw [erase_refinement]; exact argL_tcva hR hS hfo T h hx hC
  | .ADTType s Us, h, x, hx, hC => by
    simp only [argL, Bool.or_eq_true] at h
    rcases h with h | h
    swap
    · obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
      have hl := hR.val s Us h1 h2 x hx
      exact ⟨tcva_of_colls _ _ _ (Nat.lt_succ_self _) (hfo _ h2) hl.1 hC, hl.2⟩
    obtain ⟨h, he⟩ := Bool.and_eq_true_iff.mp h
    have hp : plainField S A (.ADTType s Us) = true := by simpa only [plainField] using h
    have : ∀ s tps c t xs, Asked (A' (.ADTType s tps) (.ADTV c t xs)) :=
      fun _ _ _ _ _ => ⟨AskColl.adt (C := C)⟩
    exact ⟨tcva_plain hS hx hp (eqCov_plain hS hp he), foV_of_cloFree (cloFree_plain hS hx hp)⟩
  | .TupleType Ts, h, x, hx, hC => by
    simp only [argL] at h
    cases hx with
    | tuple hx =>
    have := argLs_tcvla (A' := A') hR hS hfo Ts h (forall_of_ofTys hx) hC.tuple_inv
    simp only [erase]
    exact ⟨.tuple this.1, .tuple this.2⟩
  | .SigmaType ps U, h, x, hx, hC => by
    obtain ⟨xs, rfl⟩ : ∃ xs, x = .TupleV xs := by cases hx; exact ⟨_, rfl⟩
    have := argLs_tcvla (A' := A') hR hS hfo _ (argL_sigma h) (ofTy_sigma.mp hx) hC.tuple_inv
    rw [erase_sigma]
    exact ⟨.tuple this.1, .tuple this.2⟩
  | .IntegerType, h, x, hx, hC | .BooleanType, h, x, hx, hC | .UnitType, h, x, hx, hC | .CharType, h, x, hx, hC
  | .RealType, h, x, hx, hC | .StringType, h, x, hx, hC | .FPType _ _, h, x, hx, hC
  | .RoundingModeType, h, x, hx, hC | .BVType _ _, h, x, hx, hC | .TypeParameter _, h, x, hx, hC
  | .SetType _, h, x, hx, hC | .MapType _ _, h, x, hx, hC | .BagType _, h, x, hx, hC
  | .FunctionType _ _, h, x, hx, hC | .PropType, h, x, hx, hC | .PiType _ _, h, x, hx, hC => by
    have hl := argL_val hR hS _ h hx
    exact ⟨tcva_of_colls _ _ _ (Nat.lt_succ_self _)
      (argL_fo hfo h (by simp) (by simp) (by simp) (by simp)) hl.1 hC,
      hl.2⟩
termination_by T => 2 * sizeOf T
decreasing_by all_goals sigma_dec
/-- `argL_tcva` position by position. -/
theorem argLs_tcvla {A' : Ask} {C : List Value → Prop} [AskColl A' C] {P : Program}
    {A : Insts}
    {Tk : Id → List Ty → Option (Id × List LK)} (hR : RichIn ds (pCs P) (pSs P) Tk E fo)
    [EqsTyped P A] (hS : S.all (plainSort (pCs P) (pSs P) S A) = true)
    (hfo : ∀ T, fo T = true → FoTy P (erase T)) : ∀ (Ts : List Ty), argLs S A τ ds fo Ts = true →
    ∀ {xs : List Value}, List.Forall₂ (fun x T => OfTy (pCs P) (pSs P) T x) xs Ts →
      (∀ x ∈ xs, HasColls C x) → TCVLA A' P (erase_all Ts) xs ∧ ∀ x ∈ xs, FoV x
  | [], _, _, .nil, _ => by simp only [erase_all]; exact ⟨.nil, by simp⟩
  | T :: Ts, h, _, .cons h1 hr, hC => by
    simp only [argLs, Bool.and_eq_true] at h
    have a := argL_tcva (A' := A') hR hS hfo T h.1 h1 (hC _ (.head _))
    have b := argLs_tcvla (A' := A') hR hS hfo Ts h.2 hr fun x hx => hC x (.tail _ hx)
    simp only [erase_all]
    exact ⟨.cons a.1 b.1, fun x hx => by
      rcases List.mem_cons.mp hx with rfl | hx
      exacts [a.2, b.2 x hx]⟩
termination_by Ts => 2 * sizeOf Ts - 1
decreasing_by all_goals sigma_dec
end

/-- `argL_tcva`, where nothing more is asked. -/
theorem argL_tcv {O : Oracle} {P : Program} {A : Insts}
    {Tk : Id → List Ty → Option (Id × List LK)} (hR : RichIn ds (pCs P) (pSs P) Tk E fo)
    [EqsTyped P A] (hS : S.all (plainSort (pCs P) (pSs P) S A) = true)
    (hfo : ∀ T, fo T = true → FoTy P (erase T)) (T : Ty) (h : argL S A τ ds fo T = true)
    {x : Value} (hx : OfTy (pCs P) (pSs P) T x) : TCW O P (erase T) x ∧ FoV x :=
  have := askColl_of_asked (A := .none O)
  argL_tcva hR hS hfo T h hx (hasColls_true x)

mutual
/-- Values of a type of `argL` of the same normal form are related at the erased type. -/
theorem argL_tr {Ws : Oracle → Prop} {l : Leaf} {B : Ask} [DataFree B] {P : Program} [Takes B P l] {A : Insts}
    {Tk : Id → List Ty → Option (Id × List LK)} (hR : RichIn ds (pCs P) (pSs P) Tk E fo)
    [EqsTyped P A] (hS : S.all (plainSort (pCs P) (pSs P) S A) = true)
    (hfo : ∀ T, fo T = true → FoTy P (erase T)) (hfk : ∀ T, fo T = true → FoKeysB P (erase T)) :
    ∀ (T : Ty), argL S A τ ds fo T = true →
    ∀ {x y : Value}, OfTy (pCs P) (pSs P) T x → OfTy (pCs P) (pSs P) T y → canonD x = canonD y →
      TRq Ws P l (erase T) x y
  | .RefinementType _ T _, h, x, y, hx, hy, hc => by
    simp only [argL] at h
    cases hx with
    | refine hx => cases hy with
      | refine hy => rw [erase_refinement]; exact argL_tr (B := B) hR hS hfo hfk T h hx hy hc
  | .ADTType s Us, h, x, y, hx, hy, hc => by
    simp only [argL, Bool.or_eq_true] at h
    rcases h with h | h
    swap
    · obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
      exact .perm (hfo _ h2) (hfk _ h2).keys (hR.val s Us h1 h2 x hx).1 (hR.val s Us h1 h2 y hy).1 hc
    obtain ⟨h, he⟩ := Bool.and_eq_true_iff.mp h
    have hp : plainField S A (.ADTType s Us) = true := by simpa only [plainField] using h
    obtain rfl := eq_of_canonD_noColl x y _ (noColl_of_cloFree (cloFree_plain hS hx hp))
      (valTy_plain hS hx hp) (valTy_plain hS hy hp) hc
    have : ∀ s tps c t xs, Asked (B (.ADTType s tps) (.ADTV c t xs)) := fun s tps c t xs => ⟨DataFree.data s tps _⟩
    exact tcv_tr (A := B) (tcva_plain hS hx hp (eqCov_plain hS hp he))
  | .TupleType Ts, h, x, y, hx, hy, hc => by
    simp only [argL] at h
    cases hx with
    | tuple hx => cases hy with
      | tuple hy =>
      simp only [canonD, Value.TupleV.injEq] at hc
      simp only [erase]
      exact .tuple (argLs_trl (B := B) hR hS hfo hfk Ts h (forall_of_ofTys hx) (forall_of_ofTys hy) hc)
  | .SigmaType ps U, h, x, y, hx, hy, hc => by
    obtain ⟨xs, rfl⟩ : ∃ xs, x = .TupleV xs := by cases hx; exact ⟨_, rfl⟩
    obtain ⟨ys, rfl⟩ : ∃ ys, y = .TupleV ys := by cases hy; exact ⟨_, rfl⟩
    simp only [canonD, Value.TupleV.injEq] at hc
    rw [erase_sigma]
    exact .tuple (argLs_trl (B := B) hR hS hfo hfk _ (argL_sigma h) (ofTy_sigma.mp hx) (ofTy_sigma.mp hy) hc)
  | .SetType _, h, x, y, hx, hy, hc =>
    .perm (argL_fo hfo h (by simp) (by simp) (by simp) (by simp))
      (hfk _ (by simp only [argL, Bool.and_eq_true] at h; exact h.1.2)).keys (argL_val hR hS _ h hx).1
      (argL_val hR hS _ h hy).1 hc
  | .MapType _ _, h, x, y, hx, hy, hc =>
    .perm (argL_fo hfo h (by simp) (by simp) (by simp) (by simp))
      (hfk _ (by simp only [argL, Bool.and_eq_true] at h; exact h.1.1.2)).keys (argL_val hR hS _ h hx).1
      (argL_val hR hS _ h hy).1 hc
  | .IntegerType, h, x, y, hx, hy, hc | .BooleanType, h, x, y, hx, hy, hc
  | .UnitType, h, x, y, hx, hy, hc | .CharType, h, x, y, hx, hy, hc
  | .RealType, h, x, y, hx, hy, hc | .StringType, h, x, y, hx, hy, hc
  | .FPType _ _, h, x, y, hx, hy, hc | .RoundingModeType, h, x, y, hx, hy, hc
  | .BVType _ _, h, x, y, hx, hy, hc | .TypeParameter _, h, x, y, hx, hy, hc
  | .BagType _, h, x, y, hx, hy, hc | .FunctionType _ _, h, x, y, hx, hy, hc
  | .PropType, h, x, y, hx, hy, hc | .PiType _ _, h, x, y, hx, hy, hc =>
    .perm (argL_fo hfo h (by simp) (by simp) (by simp) (by simp)) (FoKeys.prim trivial) (argL_val hR hS _ h hx).1 (argL_val hR hS _ h hy).1 hc
termination_by T => 2 * sizeOf T
decreasing_by all_goals sigma_dec
/-- `argL_tr` position by position. -/
theorem argLs_trl {Ws : Oracle → Prop} {l : Leaf} {B : Ask} [DataFree B] {P : Program} [Takes B P l] {A : Insts}
    {Tk : Id → List Ty → Option (Id × List LK)} (hR : RichIn ds (pCs P) (pSs P) Tk E fo)
    [EqsTyped P A] (hS : S.all (plainSort (pCs P) (pSs P) S A) = true)
    (hfo : ∀ T, fo T = true → FoTy P (erase T)) (hfk : ∀ T, fo T = true → FoKeysB P (erase T)) :
    ∀ (Ts : List Ty), argLs S A τ ds fo Ts = true →
    ∀ {xs ys : List Value}, List.Forall₂ (fun x T => OfTy (pCs P) (pSs P) T x) xs Ts →
      List.Forall₂ (fun x T => OfTy (pCs P) (pSs P) T x) ys Ts → canonDs xs = canonDs ys →
      TRLq Ws P l (erase_all Ts) xs ys
  | [], _, _, _, .nil, .nil, _ => by simp only [erase_all]; exact .nil
  | T :: Ts, h, _, _, .cons h1 hr, .cons h1' hr', hc => by
    simp only [argLs, Bool.and_eq_true] at h
    simp only [canonDs, List.cons.injEq] at hc
    simp only [erase_all]
    exact .cons (argL_tr (B := B) hR hS hfo hfk T h.1 h1 h1' hc.1)
      (argLs_trl (B := B) hR hS hfo hfk Ts h.2 hr hr' hc.2)
termination_by Ts => 2 * sizeOf Ts - 1
decreasing_by all_goals sigma_dec
end

/-- The sets and maps that a value of a first-order kind consists of are as `Cd` asks. -/
theorem hasColls_of_has {T : Id → List Ty → Option (Id × List LK)} {Cd : Vals} {E : Id → Bool}
    {C : List Value → Prop} (hC : ∀ xs, Cd.coll xs → C xs) (hE : FoCtors E T) {k : LK} {v : Value}
    (h : Has T Cd k v) : foK E k = true → HasColls C v := by
  induction h with
  | tupleNil => exact fun _ => .tuple fun x hx => by cases hx
  | tupleCons _ _ ih ihr =>
    intro hk
    simp only [foK, foKs, Bool.and_eq_true] at hk
    refine .tuple fun x hx => ?_
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ih hk.1
    · exact (ihr (by simpa only [foK] using hk.2)).tuple_inv x hx
  | data hc _ _ ih =>
    exact fun hk => .adt (ih (by simpa only [foK] using hE.2 _ _ _ _ hc hk)).tuple_inv
  | tupd _ ih => exact fun hk => ih hk
  | mset _ _ _ hc ih => exact fun hk => .set (hC _ hc) fun x hx => ih x hx hk
  | mmap _ _ _ _ _ _ hc ihk ihw ihd =>
    intro hk
    simp only [foK, Bool.and_eq_true] at hk
    rw [show entryKeys _ = map_keys _ from
      (entryKeys_eq_map _).trans (map_keys_eq _).symm] at hc
    exact .map (hC _ hc) (fun a b hm => ihk a b hm hk.1.1) (fun a b hm => ihw a b hm hk.2) (ihd hk.2)
  | prim h =>
    exact fun _ => .other (by rintro _ rfl; cases h) (by rintro _ _ _ rfl; cases h)
      (by rintro _ _ rfl; cases h) (by rintro _ _ _ _ rfl; cases h)
  | any | code | fn => exact fun hk => by cases hk
  | _ => exact fun _ => .other (by simp) (by simp) (by simp) (by simp)

mutual
/-- The sets and maps that a value of `TCV` consists of have distinct elements and keys. -/
theorem hasColls_of_tcv {O : Oracle} {P : Program} : ∀ {T : Ty} {v : Value},
    TCVA (.admitted O P) P T v → HasColls (Dist O P) v
  | T, v, .base h => by
    refine .other ?_ ?_ ?_ ?_ <;> (intros; rintro rfl; cases T <;> simp [baseV] at h)
  | _, _, .tuple h => .tuple (hasColls_of_tcvl h)
  | _, _, .adt (hA := _) _ h _ _ => .adt (hasColls_of_tcvl h)
  | _, _, .prop _ _ _ _ => .other (by simp) (by simp) (by simp) (by simp)
  | _, _, .set (hA := hA) h _ => .set hA.out (hasColls_of_tcve h)
  | _, _, .bag (hA := _) _ _ => .other (by simp) (by simp) (by simp) (by simp)
  | _, _, .map (hA := hA) h hd _ => .map hA.out (fun a b hm => (hasColls_of_tcvm h a b hm).1)
      (fun a b hm => (hasColls_of_tcvm h a b hm).2) (hasColls_of_tcv hd)
  | _, _, .refine h => hasColls_of_tcv h
  | _, _, .clo (hA := _) _ _ _ _ _ _ _ _ => .other (by simp) (by simp) (by simp) (by simp)
/-- `hasColls_of_tcv` position by position. -/
theorem hasColls_of_tcvl {O : Oracle} {P : Program} : ∀ {Ts : List Ty} {xs : List Value},
    TCVLA (.admitted O P) P Ts xs → ∀ x ∈ xs, HasColls (Dist O P) x
  | _, _, .nil => fun _ h => by cases h
  | _, _, .cons h t => List.forall_mem_cons.mpr ⟨hasColls_of_tcv h, hasColls_of_tcvl t⟩
/-- `hasColls_of_tcv` of the elements of a set. -/
theorem hasColls_of_tcve {O : Oracle} {P : Program} : ∀ {T : Ty} {xs : List Value},
    TCVEA (.admitted O P) P T xs → ∀ x ∈ xs, HasColls (Dist O P) x
  | _, _, .nil => fun _ h => by cases h
  | _, _, .cons h t => List.forall_mem_cons.mpr ⟨hasColls_of_tcv h, hasColls_of_tcve t⟩
/-- `hasColls_of_tcv` of the entries of a map. -/
theorem hasColls_of_tcvm {O : Oracle} {P : Program} : ∀ {K V : Ty} {xs : List MapEntry},
    TCVMA (.admitted O P) P K V xs → ∀ a b, MapEntry.MapEntry a b ∈ xs →
      HasColls (Dist O P) a ∧ HasColls (Dist O P) b
  | _, _, _, .nil => fun _ _ h => by cases h
  | _, _, _, .cons h hv t => fun a b hm => by
    rcases List.mem_cons.mp hm with he | hm
    · cases he; exact ⟨hasColls_of_tcv h, hasColls_of_tcv hv⟩
    · exact hasColls_of_tcvm t a b hm
end

/-- Arguments of a type of `argL` that are lowered to values of the same normal form, so to the
same value up to the order of sets and maps, are of one class. -/
theorem argL_csame [ByResults] {O : Oracle} {P : Program} [EvalAdmits (.admitted O P) P] {A : Insts} (hds : DsIn ds A) {K : CMap} {C : Codes}
    {CT CT' : DCodes} (hrp : C.Plain) (hR : RichIn ds (pCs P) (pSs P) K.kinds E fo)
    (hSE : ∀ i, S.contains i = true → E i = true) (hK : ∀ c tps d tps' c', K c tps = some c' → K d tps' = some c' → c = d)
    (hE : FoCtors E K.kinds) [EqsTyped P A] (hS : S.all (plainSort (pCs P) (pSs P) S A) = true)
    (hfo : ∀ T, fo T = true → FoTy P (erase T)) {T : Ty} (h : argL S A τ ds fo T = true)
    (hfk : ∀ T, fo T = true → FoKeysB P (erase T)) {x y a b : Value} (hx : OfTy (pCs P) (pSs P) T x) (hy : OfTy (pCs P) (pSs P) T y)
    (hCx : HasColls (Dist O P) x) (hCy : HasColls (Dist O P) y)
    (h1 : VK K C (valK τ ds T) x a CT) (h2 : VK K C (valK τ ds T) y b CT')
    (hc : canonD a = canonD b) (sx : ByResults.on → PerS O P (erase T) x x)
    (sy : ByResults.on → PerS O P (erase T) y y) : CSame O P (erase T) x y := by
  have fx := argL_tcva (A' := .admitted O P) hR hS hfo T h hx hCx
  have fy := argL_tcva (A' := .admitted O P) hR hS hfo T h hy hCy
  have hxy := (vk_canonD hrp hK hE (argL_foK hds hSE hR.el (plainSorts_erased hS) h) h1 h2 fx.2 fy.2).mpr hc
  exact .step ⟨selfT_of_tcv fx.1 sx, selfT_of_tcv fy.1 sy, .inl
    (.tr _ leafOks_self (argL_tr (B := .admitted O P) hR hS hfo hfk T h hx hy hxy) (argL_tr (B := .admitted O P) hR hS hfo hfk T h hy hx hxy.symm))⟩

/-- The kind of a type of a field of a plain sort is first-order. -/
theorem plainField_foK {A : Insts} : ∀ T : Ty, PlainFieldE S A T →
    foK (S.contains ·) (fieldKindOfTy A.name T) = true
  | .RefinementType _ T _, h => plainField_foK T h
  | .IntegerType, _ | .BooleanType, _ => rfl
  | .ADTType s _, h => by
    simp only [fieldKindOfTy, foK, List.contains_iff_mem]; exact h.1
  | .UnitType, h | .CharType, h | .RealType, h | .StringType, h | .BVType _ _, h | .FPType _ _, h
  | .RoundingModeType, h | .TypeParameter _, h | .TupleType _, h | .SetType _, h | .BagType _, h
  | .MapType _ _, h | .FunctionType _ _, h | .PropType, h | .PiType _ _, h | .SigmaType _ _, h =>
    h.elim

/-- The constructors of the plain sorts have fields of first-order kinds. -/
theorem foCtors_plain {L : Link} {R : InputRead}
    (hS : S.all (plainSort R.ctors R.sorts S (L.ins R)) = true) :
    FoCtors (S.contains ·) (L.sig R).kinds := by
  refine ⟨link_kindsFn L R, fun c s tps ks hc hs => ?_⟩
  obtain ⟨fs, hl, -, rfl, rfl⟩ := link_kinds_inv hc
  obtain ⟨hmem, _⟩ := Inox.Simplified.lookup_ctor_mem hl
  obtain ⟨tparams, inv, eq, hls, hlen, herase, hcs, -⟩ :=
    plainSort_spec (List.all_eq_true.mp hS s (List.contains_iff_mem.mp hs))
  have hfs := hcs _ _ _ hmem rfl
  simp only [List.all_eq_true] at hfs
  rw [instFields_eq, instFieldsA_of hls,
    fieldKinds_nfn L R (plainSort_rich (List.all_eq_true.mp hS s (List.contains_iff_mem.mp hs)))
      (fun f T hm => nfn_of_plainField (hfs (.Param f T) hm))
      fun p hp => notRich_plain hS (by cases p; exact hfs _ hp)]
  have hA : ∀ s ∈ S, erase_all ((L.ins R).targs s) = (L.ins R).targs s := fun s h =>
    (plainSort_spec (List.all_eq_true.mp hS s h)).choose_spec.choose_spec.choose_spec.2.2.1
  have key : ∀ ps : List Param, (∀ p ∈ ps, plainField S (L.ins R) (paramTy p) = true) →
      foKs (S.contains ·) (ps.map (fieldKindOf L.nm)) = true := by
    intro ps
    induction ps with
    | nil => intro _; rfl
    | cons p ps ih =>
      intro h
      simp only [List.map_cons, foKs, Bool.and_eq_true]
      exact ⟨by obtain ⟨f, T⟩ := p; exact plainField_foK (A := L.ins R) _ (plainFieldE_of hA (h (.Param f T) (by simp))), ih fun q hq => h q (List.mem_cons_of_mem _ hq)⟩
  exact key _ fun ⟨f, T⟩ hm => hfs (.Param f T) hm

end Args

/-! ## Arguments that Logos can't tell apart -/

theorem qArg_plain {S : List Id} : ∀ {T : Ty}, plainQField S T = true → qArg S T = true
  | .IntegerType, _ | .BooleanType, _ | .RealType, _ | .StringType, _ | .BVType _ _, _ => rfl
  | .ADTType s [], h => h
  | .TupleType Ts, h => by
    simp only [plainQField] at h; simp only [qArg]; exact qArgs_plains h
  | .ADTType _ (_ :: _), h | .UnitType, h | .CharType, h | .FPType _ _, h | .RoundingModeType, h
  | .TypeParameter _, h | .SetType _, h | .BagType _, h | .MapType _ _, h | .FunctionType _ _, h
  | .PropType, h | .RefinementType _ _ _, h | .PiType _ _, h | .SigmaType _ _, h => by
    simp [plainQField] at h
where
  qArgs_plains : ∀ {Ts : List Ty}, plainQFields S Ts = true → qArgs S Ts = true
  | [], _ => rfl
  | T :: Ts, h => by
    simp only [plainQFields, Bool.and_eq_true] at h
    simp only [qArgs, Bool.and_eq_true]
    exact ⟨qArg_plain h.1, qArgs_plains h.2⟩

theorem qArgs_iff {S : List Id} : ∀ {Ts : List Ty}, qArgs S Ts = true ↔ ∀ T ∈ Ts, qArg S T = true
  | [] => by simp [qArgs]
  | T :: Ts => by simp [qArgs, qArgs_iff (Ts := Ts)]

/-- The datatypes of fields of `plainQField` are of fields of `qArg`. -/
theorem foData_of_plain {D : List Data} {S : List Id} (h : S.all (plainData D S) = true) :
    S.all (foData D S) = true := by
  refine List.all_eq_true.mpr fun s hs => ?_
  have h := List.all_eq_true.mp h s hs
  unfold plainData at h
  unfold foData
  split at h
  · simp only [List.all_eq_true] at h ⊢
    exact fun c hc f hf => qArg_plain (h c hc f hf)
  · cases h

mutual
/-- Values of the query of a type of `qArg` hold no function values. -/
theorem foV_qArg {D : List Data} (hD : DataOk D) {S : List Id} (hS : S.all (foData D S) = true) :
    ∀ (v : Value) (T : Ty), qArg S T = true → HasV D v T → FoV v
  | .IntV _, _, _, _ | .BoolV _, _, _, _ | .UnitV, _, _, _ | .CharV _, _, _, _ | .RealV _ _, _, _, _
  | .StringV _, _, _, _ | .BVV _ _ _, _, _, _ | .FPV _ _ _, _, _, _ | .RoundingModeV _, _, _, _ | .GenericV _ _, _, _, _ =>
    .prim rfl
  | .TupleV vs, T, hT, h => by
    cases T <;> simp only [HasV] at h
    simp only [qArg] at hT
    exact .tuple (foV_qArgs hD hS vs _ hT h.2)
  | .ADTV c tps vs, T, hT, h => by
    cases T with
    | ADTType s args =>
      cases args with
      | cons _ _ => simp [qArg] at hT
      | nil =>
      simp only [HasV] at h
      obtain ⟨-, d, i, fs, hc, hd, hvs⟩ := h
      simp only [qArg, List.contains_iff_mem] at hT
      have hp := List.all_eq_true.mp hS s hT
      simp only [foData] at hp
      split at hp
      · next d0 hd0 =>
        obtain ⟨hd0m, hd0n⟩ := findData_spec hd0
        have := data_eq_of_name hD.nodup (findCtor_spec hc).1 hd0m (hd.trans hd0n.symm)
        subst this
        have hcm := List.mem_of_getElem? (findCtor_spec hc).2
        have hfs := List.all_eq_true.mp (List.all_eq_true.mp hp _ hcm)
        refine .adt (foV_qArgs hD hS vs _ (qArgs_iff.mpr fun T hT => ?_) hvs)
        obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hT
        exact hfs f hf
      · cases hp
    | _ => simp [HasV] at h
  | .SetV _ xs, T, hT, h => by
    cases T <;> simp only [HasV] at h
    simp only [qArg] at hT
    exact .set (foV_qAll hD hS xs _ hT h.2.2)
  | .MapV _ _ es d, T, hT, h => by
    cases T <;> simp only [HasV] at h
    simp only [qArg, Bool.and_eq_true] at hT
    have he := foV_qEs hD hS es _ _ hT.1 hT.2 h.2.2.2.2.2.2
    exact .map (foV_qArg hD hS d _ hT.2 h.2.2.2.2.2.1) (fun a b hm => (he a b hm).1)
      fun a b hm => (he a b hm).2
  | .ClosureV _ _ _, T, hT, h => by cases T <;> simp [HasV, qArg] at h hT
  | .PropV _ _, T, _, h | .BagV _ _, T, _, h => by cases T <;> simp [HasV] at h
/-- `foV_qArg` position by position. -/
theorem foV_qArgs {D : List Data} (hD : DataOk D) {S : List Id} (hS : S.all (foData D S) = true) :
    ∀ (vs : List Value) (Ts : List Ty), qArgs S Ts = true → HasVs D vs Ts → ∀ v ∈ vs, FoV v
  | [], _, _, _ => by simp
  | v :: vs, [], _, h => by simp [HasVs] at h
  | v :: vs, T :: Ts, hT, h => fun x hx => by
    simp only [qArgs, Bool.and_eq_true] at hT
    simp only [HasVs] at h
    rcases List.mem_cons.mp hx with he | hx
    · rw [he]; exact foV_qArg hD hS v T hT.1 h.1
    · exact foV_qArgs hD hS vs Ts hT.2 h.2 x hx
/-- `foV_qArg` of the elements of a set. -/
theorem foV_qAll {D : List Data} (hD : DataOk D) {S : List Id} (hS : S.all (foData D S) = true) :
    ∀ (vs : List Value) (T : Ty), qArg S T = true → HasVall D vs T → ∀ v ∈ vs, FoV v
  | [], _, _, _ => by simp
  | v :: vs, T, hT, h => fun x hx => by
    simp only [HasVall] at h
    rcases List.mem_cons.mp hx with he | hx
    · rw [he]; exact foV_qArg hD hS v T hT h.1
    · exact foV_qAll hD hS vs T hT h.2 x hx
/-- `foV_qArg` of the entries of a map. -/
theorem foV_qEs {D : List Data} (hD : DataOk D) {S : List Id} (hS : S.all (foData D S) = true) :
    ∀ (es : List MapEntry) (A B : Ty), qArg S A = true → qArg S B = true → HasEs D es A B →
      ∀ a b, MapEntry.MapEntry a b ∈ es → FoV a ∧ FoV b
  | [], _, _, _, _, _ => by simp
  | .MapEntry k v :: es, A, B, hA, hB, h => fun a b hm => by
    simp only [HasEs] at h
    rcases List.mem_cons.mp hm with he | hm
    · simp only [MapEntry.MapEntry.injEq] at he
      rw [he.1, he.2]
      exact ⟨foV_qArg hD hS k A hA h.1, foV_qArg hD hS v B hB h.2.1⟩
    · exact foV_qEs hD hS es A B hA hB h.2.2 a b hm
end

/-- Values of the query of types of `qArg` that are the same values of Logos have the same normal
forms for the equality of the semantics (`canonK`). -/
theorem trVs_canonKs {D : List Data} (hD : DataOk D) {S : List Id}
    (hS : S.all (foData D S) = true) :
    ∀ (vs vs' : List Value) (Ts : List Ty), (∀ T ∈ Ts, qArg S T = true) →
      HasVs D vs Ts → HasVs D vs' Ts → vs.map (trV D) = vs'.map (trV D) → canonKs vs = canonKs vs'
  | [], [], _, _, _, _, _ => rfl
  | v :: vs, v' :: vs', T :: Ts, hT, h1, h2, h => by
    simp only [HasVs] at h1 h2
    simp only [List.map_cons, List.cons.injEq] at h
    have hq := hT T (.head _)
    simp only [canonKs, (trV_canonK hD h1.1 h2.1 (foV_qArg hD hS v T hq h1.1)
      (foV_qArg hD hS v' T hq h2.1)).mp h.1,
      trVs_canonKs hD hS vs vs' Ts (fun U hU => hT U (.tail _ hU)) h1.2 h2.2 h.2]
  | [], _ :: _, _, _, _, _, h | _ :: _, [], _, _, _, _, h => by simp at h
  | _ :: _, _ :: _, [], _, h1, _, _ => by simp [HasVs] at h1

/-- `trVs_canonKs`, where the types of the arguments hold no map over Booleans or bit-vectors: the
arguments have one normal form `canonD`. -/
theorem trVs_canonDs {D : List Data} (hD : DataOk D) {S : List Id}
    (hS : S.all (foData D S) = true) :
    ∀ (vs vs' : List Value) (Ts : List Ty), (∀ T ∈ Ts, qArg S T = true) →
      (∀ T ∈ Ts, finFreeD D T = true) →
      HasVs D vs Ts → HasVs D vs' Ts → vs.map (trV D) = vs'.map (trV D) → canonDs vs = canonDs vs'
  | [], [], _, _, _, _, _, _ => rfl
  | v :: vs, v' :: vs', T :: Ts, hT, hf, h1, h2, h => by
    simp only [HasVs] at h1 h2
    simp only [List.map_cons, List.cons.injEq] at h
    have hq := hT T (.head _)
    have hfT := hf T (.head _)
    simp only [canonDs, (trV_canonD hD h1.1 h2.1 (foV_qArg hD hS v T hq h1.1)
      (foV_qArg hD hS v' T hq h2.1) (noFin_hasV hfT h1.1) (noFin_hasV hfT h2.1)).mp h.1,
      trVs_canonDs hD hS vs vs' Ts (fun U hU => hT U (.tail _ hU)) (fun U hU => hf U (.tail _ hU))
        h1.2 h2.2 h.2]
  | [], _ :: _, _, _, _, _, _, h | _ :: _, [], _, _, _, _, _, h => by simp at h
  | _ :: _, _ :: _, [], _, _, h1, _, _ => by simp [HasVs] at h1

theorem eq_int_of_canonD {v : Value} {i : Int} (h : canonD (.IntV i) = canonD v) : v = .IntV i := by
  cases v <;> simp_all [canonD]

theorem eq_clo_of_canonD {v : Value} {ps : List Param} {b : Expr} {e : Env}
    (h : canonD (.ClosureV ps b e) = canonD v) : v = .ClosureV ps b e := by
  cases v <;> simp_all [canonD]

/-- Arguments of the normal forms of arguments that are the same up to closures of the same
function and code are the same up to such closures as arguments of the normal forms of the latter:
the normal form keeps closures. -/
theorem canonDs_sameArgs : ∀ {us vs ws : List Value}, canonDs us = canonDs vs →
    List.Forall₂ SameArg vs ws → ∃ us', List.Forall₂ SameArg us us' ∧ canonDs us' = canonDs ws
  | [], [], _, _, .nil => ⟨[], .nil, rfl⟩
  | u :: _, _ :: _, w :: _, h, .cons h' hs' => by
    simp only [canonDs, List.cons.injEq] at h
    obtain ⟨us', h1, h2⟩ := canonDs_sameArgs h.2 hs'
    rcases h' with rfl | ⟨g, ps, qs, j, rfl, rfl, hp⟩
    · exact ⟨u :: us', .cons (.inl rfl) h1, by simp only [canonDs, h.1, h2]⟩
    · obtain rfl : u = mkClo g ps j := eq_clo_of_canonD (by simpa only [mkClo] using h.1.symm)
      exact ⟨mkClo g qs j :: us', .cons (.inr ⟨g, ps, qs, j, rfl, rfl, hp⟩) h1, by
        simp only [canonDs, h2]⟩
  | [], _ :: _, _, h, _ | _ :: _, [], _, h, _ => by simp [canonDs] at h

mutual
/-- The kind of the values of a type of `argL`, which hold no function values, is that of `valK`. -/
theorem argL_argK {S : List Id} {A : Insts} {τ : List (Id × Id)} {ds : Insts}
    {fo : Ty → Bool} {cg : List (Ty × Id)} : ∀ {T : Ty}, argL S A τ ds fo T = true →
      argK τ ds cg T = valK τ ds T
  | .RefinementType _ T _, h => by simp only [argL] at h; simp only [argK, valK, argL_argK h]
  | .TupleType Ts, h => by simp only [argL] at h; simp only [argK, valK, argLs_argKs h]
  | .SetType E, h => by
    simp only [argL, Bool.and_eq_true, Option.isSome_iff_exists] at h
    obtain ⟨⟨⟨e, he⟩, -⟩, -⟩ := h
    simp only [argK, valK, ekOf, he, Option.map_some, Option.getD_some]
  | .MapType A B, h => by
    simp only [argL, Bool.and_eq_true, Option.isSome_iff_exists] at h
    obtain ⟨⟨⟨⟨⟨⟨k, hk⟩, w, hw⟩, hc⟩, -⟩, -⟩, -⟩ := h
    simp only [argK, valK, ekOf, hk, hw, hc, Option.getD_some]
  | .IntegerType, _ | .BooleanType, _ | .UnitType, _ | .CharType, _ | .RealType, _
  | .StringType, _ | .BVType _ _, _ | .FPType _ _, _ | .RoundingModeType, _ | .TypeParameter _, _
  | .ADTType _ _, _ | .BagType _, _ | .PropType, _ | .SigmaType _ _, _ => by
    simp only [argK]
  | .FunctionType _ _, h | .PiType _ _, h => by simp [argL] at h
/-- `argL_argK` of each type. -/
theorem argLs_argKs {S : List Id} {A : Insts} {τ : List (Id × Id)} {ds : Insts}
    {fo : Ty → Bool} {cg : List (Ty × Id)} : ∀ {Ts : List Ty}, argLs S A τ ds fo Ts = true →
      argKs τ ds cg Ts = valKs τ ds Ts
  | [], _ => rfl
  | T :: Ts, h => by
    simp only [argLs, Bool.and_eq_true] at h
    simp only [argKs, valKs, argL_argK h.1, argLs_argKs h.2]
end

/-- The kind of a parameter that is no function value is that of its values. -/
theorem paramKind_argK {τ : List (Id × Id)} {ds : Insts} {fg cg : List (Ty × Id)} {T : Ty}
    (h : isFnTy T = false) : paramKind τ ds fg cg T = argK τ ds cg T := by
  cases T <;> first | rfl | simp [isFnTy] at h

theorem argL_paramKind {S : List Id} {A : Insts} {τ : List (Id × Id)} {ds : Insts}
    {fo : Ty → Bool} {fg cg : List (Ty × Id)} {T : Ty} (h : argL S A τ ds fo T = true) :
    paramKind τ ds fg cg T = valK τ ds T := by
  rw [paramKind_argK (argL_isFnTy h), argL_argK h]

end Inox.Joined
