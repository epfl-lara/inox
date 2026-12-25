/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.KeyKinds
public import Inox.ValueCount
import all Inox.Semantics

@[expose] public section

/-!
# The keys of maps of each kind are no more than the count of their types

The values of a first-order kind that the bag encoding relates are values of each type of the kind
(`KTyF`) that the program counts as finite (`rel_typed`), where the elements are values of their types
and the constructors of the signature have fields of the kinds of the fields of the program
(`KindsTyped`). Their values that are pairwise not equal are then no more than the count of the type
(`Inox.ValueCount.keyBound_typed`), which gives the bound of `KeyMaps` (`KindsTyped.maps`).
-/

namespace Inox.Encoded

open Inox.Semantics Inox.Bags

/-! ## The parts of a type that the program counts are counted -/

namespace Counts
variable {ss : List ADTSort} {cs : List Constructor}

theorem count_int {j c : Int} : count_upto ss cs j c .IntegerType = none := by
  rw [count_upto.eq_def]
theorem count_real {j c : Int} : count_upto ss cs j c .RealType = none := by
  rw [count_upto.eq_def]
theorem count_string {j c : Int} : count_upto ss cs j c .StringType = none := by
  rw [count_upto.eq_def]
theorem count_bag {j c : Int} {u : Ty} : count_upto ss cs j c (.BagType u) = none := by
  rw [count_upto.eq_def]
theorem count_tuple {j c : Int} {ts : List Ty} :
    count_upto ss cs j c (.TupleType ts) = count_product ss cs j c ts := by
  rw [count_upto.eq_def]

theorem count_set {j c m : Int} {u : Ty} (h : count_upto ss cs j c (.SetType u) = some m) :
    ∃ n, count_upto ss cs j c u = some n := by
  rw [count_upto.eq_def] at h
  simp only at h
  split at h
  · exact ⟨_, ‹_›⟩
  · cases h

theorem count_map {j c m : Int} {u w : Ty} (h : count_upto ss cs j c (.MapType u w) = some m) :
    (∃ n, count_upto ss cs j c u = some n) ∧ ∃ n, count_upto ss cs j c w = some n := by
  rw [count_upto.eq_def] at h
  simp only at h
  split at h
  · split at h
    · exact ⟨⟨_, ‹count_upto ss cs j c u = some _›⟩, ⟨_, ‹_›⟩⟩
    · cases h
  · cases h

theorem count_cons {j c m : Int} {t : Ty} {ts : List Ty}
    (h : count_product ss cs j c (t :: ts) = some m) :
    (∃ n, count_upto ss cs j c t = some n) ∧ ∃ n, count_product ss cs j c ts = some n := by
  rw [count_product.eq_def] at h
  simp only at h
  split at h
  · split at h
    · exact ⟨⟨_, ‹count_upto ss cs j c t = some _›⟩, ⟨_, ‹_›⟩⟩
    · cases h
  · cases h

theorem count_adt {j c m : Int} {s : Id} {ts : List Ty}
    (h : count_upto ss cs j c (.ADTType s ts) = some m) :
    ∃ n tparams inv, lookup_sort ss s = .Ok (.Sort n tparams inv none) ∧
      count_ctors ss cs j c s (zip_params tparams ts) cs = some m := by
  rw [count_upto.eq_def] at h
  simp only at h
  split at h
  · exact ⟨_, _, _, ‹_›, h⟩
  · cases h

theorem count_ctors_mem {j c : Int} {s : Id} {targs : List Param} :
    ∀ {xs : List Constructor} {m : Int}, count_ctors ss cs j c s targs xs = some m →
    ∀ {c' : Id} {fs : List Param}, Constructor.Constructor c' s fs ∈ xs →
      ∃ n, count_product ss cs (j - 1) c (erase_all (subst_types targs (param_types fs))) = some n
  | [], _, _, _, _, hm => by cases hm
  | .Constructor d s2 gs :: rest, m, h, c', fs, hm => by
    rw [count_ctors.eq_def] at h
    by_cases hj : j ≤ 0
    · simp [hj] at h
    · simp only [hj, ↓reduceDIte] at h
      split at h
      · rename_i m' hr
        rcases List.mem_cons.1 hm with he | hm
        · cases he
          simp only [↓reduceDIte] at h
          split at h
          · exact ⟨_, ‹_›⟩
          · cases h
        · exact count_ctors_mem hr hm
      · cases h

end Counts
open Counts

private theorem lookup_ctor_mem' : ∀ {cs : List Constructor} {c : Id} {k : Constructor},
    lookup_ctor cs c = .Ok k → k ∈ cs
  | [], _, _, h => by simp [lookup_ctor] at h
  | .Constructor d _ _ :: rest, c, k, h => by
    rw [lookup_ctor] at h
    split at h
    · cases h; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (lookup_ctor_mem' h)

private theorem erase_all_erase_all : ∀ ts : List Ty, erase_all (erase_all ts) = erase_all ts
  | [] => rfl
  | t :: ts => by simp only [erase_all, erase_erase, erase_all_erase_all ts]

private theorem mem_zip_of {α β : Type} : ∀ {xs : List α} {ys : List β} {a : α}, a ∈ xs →
    xs.length = ys.length → ∃ b, (a, b) ∈ xs.zip ys
  | [], _, _, h, _ => by cases h
  | _ :: _, [], _, _, hl => by simp at hl
  | x :: xs, y :: ys, a, h, hl => by
    rcases List.mem_cons.1 h with rfl | h
    · exact ⟨y, by simp⟩
    · obtain ⟨b, hb⟩ := mem_zip_of h (by simpa using hl)
      exact ⟨b, by simp [hb]⟩

mutual
theorem KTyF.foK {ar : Id → Option Nat} {pk : Kind} {T : Nat → Ty} :
    ∀ {k : Kind} {t : Ty}, KTyF ar pk T k t → foK k = true
  | _, _, .elem _ | _, _, .int | _, _, .bool | _, _, .prim | _, _, .adt _ _
  | _, _, .tparam _ => by
    simp [foKind]
  | k, _, .bag h => by cases k <;> simp_all [bagKd, foKind]
  | _, _, .tuple h => by simp only [foKind]; exact KTysF.foKs h
  | _, _, .set h => by simp only [foKind]; exact KTyF.foK h
  | _, _, .map h h' => by simp only [foKind, Bool.and_eq_true]; exact ⟨KTyF.foK h, KTyF.foK h'⟩
  | _, _, .app _ hf _ _ => by simp only [foKind, Bool.true_and]; exact hf
theorem KTysF.foKs {ar : Id → Option Nat} {pk : Kind} {T : Nat → Ty} :
    ∀ {ks : List Kind} {ts : List Ty}, KTysF ar pk T ks ts → Encoded.foKs ks = true
  | _, _, .nil => rfl
  | _, _, .cons h hs => by simp only [foKinds, Bool.and_eq_true]; exact ⟨KTyF.foK h, KTysF.foKs hs⟩
end

/-- What the bound on the keys of maps asks of a signature `S` whose types of keys are those of `KTy`
(`KeysK`): the types of the elements are of their kinds, and the constructors of `S` have fields of the
kinds of the fields of the program, at the types of the kinds of their sorts. -/
structure KindsTyped (ss : List ADTSort) (cs : List Constructor) (T0 TF : Nat → Ty) (S : Sig)
    (ar : Id → Option Nat) (kf : Nat → Bool) : Prop where
  keys : KeysK S ar kf
  /-- The erased types of the elements that key types hold. -/
  tys : ∀ i, kf i = true → TF i = erase (T0 i)
  elems : ∀ i, kf i = true → foK (S.elemKind i) = true →
    KTyF ar S.paramKind TF (S.elemKind i) (TF i)
  ctors : ∀ c s fs, S.ctors c = some (s, fs) →
    (∃ A, S.fo A ∧ foKinds A (fs.map Prod.snd) = true) → ∀ (ts : List Ty) n tparams inv,
    lookup_sort ss s = .Ok (.Sort n tparams inv none) → ar s = some ts.length →
    KTysF ar S.paramKind TF (List.replicate ts.length S.paramKind) ts →
    ∃ c' fs', lookup_ctor cs c = .Ok (.Constructor c' s fs') ∧
      KTysF ar S.paramKind TF (fs.map Prod.snd)
        (erase_all (subst_types (zip_params tparams ts) (param_types fs')))
  pctors : ∀ c s fs, S.pctors c = some (s, fs) →
    (∃ A, S.fo A ∧ foKinds A (fs.map Prod.snd) = true) →
    ∀ (ks : List Kind) (ts : List Ty) n tparams inv,
    lookup_sort ss s = .Ok (.Sort n tparams inv none) → ar s = some ts.length → foKs ks = true →
    (ks.drop ts.length).all bagKd = true → KTysF ar S.paramKind TF (ks.take ts.length) ts →
    ∃ c' fs', lookup_ctor cs c = .Ok (.Constructor c' s fs') ∧
      KTysF ar S.paramKind TF ((substFields ks fs).map Prod.snd)
        (erase_all (subst_types (zip_params tparams ts) (param_types fs')))

section
variable {O : Oracle} {P : Program} {N : Names} {R : Nat → Value → Value → Prop}
  {E : Nat → Value → Value → Bool} {T0 : Nat → Ty} {S : Sig} {ar : Id → Option Nat}
  {ss : List ADTSort} {cs : List Constructor} {kf : Nat → Bool} {TF : Nat → Ty} (hK : KindsTyped ss cs T0 TF S ar kf)
  (hR : ∀ i v v', R i v v' → ∀ j m, count_upto ss cs j 1 (TF i) = some m →
    ValueCount.Typed ss cs (TF i) v)
include hK hR

omit hK hR in
private theorem typed_tuple {ts : List Ty} {vs : List Value}
    (h : ValueCount.Typed ss cs (.TupleType ts) (.TupleV vs)) : ValueCount.TypedL ss cs ts vs := by
  cases h with
  | tuple h => exact h
  | prim h _ => simp [ValueCount.primTy] at h

omit hK hR in
private theorem prim_typed {c : Inox.Prim.PrimC} {v : Value} (h : c.has v = true)
    {j m : Int} (hm : count_upto ss cs j 1 (classTy c) = some m) : ValueCount.Typed ss cs (classTy c) v := by
  cases c with
  | real => simp only [classTy, count_real] at hm; cases hm
  | string => simp only [classTy, count_string] at hm; cases hm
  | unit | char | bv _ _ | rm =>
    refine .prim rfl ?_
    cases v <;> simp_all [Inox.Prim.PrimC.has, prim_has_type, classTy]
  | fp e s =>
    refine .prim rfl ?_
    cases v <;> simp only [Inox.Prim.PrimC.has, decide_eq_true_eq, Bool.false_eq_true] at h
    obtain ⟨rfl, rfl, -, ⟨h1, h2⟩, h3⟩ := h
    simp [prim_has_type, classTy, h1, h2, h3]

/-- The values of a first-order kind that the encoding relates are values of each type of the kind
that the program counts as finite, where those of the elements are. -/
theorem rel_typed {A : Id → Bool} (hA : S.fo A) {k : Kind} {v v' : Value}
    (h : Rel O P N R E T0 S k v v') : foKind A k = true → ∀ {t : Ty}, KTyF ar S.paramKind TF k t → erase t = t →
      ∀ {j m : Int}, count_upto ss cs j 1 t = some m → ValueCount.Typed ss cs t v := by
  induction h with
  | elem i v v' h => intro hfo t ht _ j m hm; cases ht with
    | elem => exact hR i v v' h j m hm
    | bag h => cases h
  | int n =>
    intro hfo t ht _ j m hm
    cases ht with
    | int => rw [count_int] at hm; cases hm
    | bag => rw [count_bag] at hm; cases hm
  | bool b => intro hfo t ht _ j m hm; cases ht with
    | bool => exact .prim rfl rfl
    | bag h => cases h
  | bag => intro hfo t ht _ j m hm; cases ht; rw [count_bag] at hm; cases hm
  | tupleNil => intro hfo t ht _ j m hm; cases ht with
    | tuple h => cases h; exact .tuple .nil
    | bag h => cases h
  | tupleCons _ _ ih ihr =>
    intro hfo t ht he j m hm
    cases ht with
    | bag h => cases h
    | tuple h =>
      cases h with
      | cons h1 hs =>
        simp only [foKind, foKinds, Bool.and_eq_true] at hfo
        simp only [erase, erase_all, Ty.TupleType.injEq, List.cons.injEq] at he
        rw [count_tuple] at hm
        obtain ⟨⟨_, h1m⟩, ⟨_, hsm⟩⟩ := count_cons hm
        refine .tuple (.cons (ih hfo.1 h1 he.1 h1m) (typed_tuple (ihr hfo.2 (.tuple hs) ?_ (by rw [count_tuple]; exact hsm))))
        simp only [erase, he.2]
  | adt hc hr _ ih =>
    intro hfo t ht he j m hm
    cases ht with
    | bag h => cases h
    | adt ha h =>
      obtain ⟨n, tparams, inv, hs, hcs⟩ := count_adt hm
      have hff := (hA.1 _ _ _ hc hfo).1
      obtain ⟨c', fs', hl, hf⟩ := hK.ctors _ _ _ hc ⟨A, hA, hff⟩ _ n tparams inv hs ha h
      obtain ⟨_, hfm⟩ := count_ctors_mem hcs (lookup_ctor_mem' hl)
      exact .adt hl hs (typed_tuple (ih hff (.tuple hf) (by simp only [erase, erase_all_erase_all])
        (by rw [count_tuple]; exact hfm)))
  | closure => intro hfo t ht; cases ht with | bag h => cases h
  | const => intro hfo t ht; cases ht with | bag h => cases h
  | prim c v h => intro hfo t ht _ j m hm; cases ht with
    | prim => exact prim_typed h hm
    | bag h => cases h
  | other =>
    intro hfo t ht _ j m hm
    cases ht with
    | tparam => rw [count_upto.eq_def] at hm; cases hm
    | bag h => cases h
  | app hc hr _ _ ih =>
    intro hfo t ht he j m hm
    cases ht with
    | bag h => cases h
    | app ha hks hb h =>
      obtain ⟨n, tparams, inv, hs, hcs⟩ := count_adt hm
      simp only [foKind, Bool.and_eq_true] at hfo
      have hff := (hA.2 _ _ _ hc hfo.1).1
      obtain ⟨c', fs', hl, hf⟩ := hK.pctors _ _ _ hc ⟨A, hA, hff⟩ _ _ n tparams inv hs ha hks hb h
      obtain ⟨_, hfm⟩ := count_ctors_mem hcs (lookup_ctor_mem' hl)
      exact .adt hl hs (typed_tuple (ih (by simp only [foKind, substFields_snd]; exact foKinds_subst hfo.2 _ hff) (.tuple hf) (by simp only [erase, erase_all_erase_all])
        (by rw [count_tuple]; exact hfm)))
  | map kt kt' vt vt' xs xs' d d' hl _ _ _ _ _ hkk ihk ihw ihd =>
    intro hfo t ht he j m hm
    cases ht with
    | bag h => cases h
    | map h1 h2 =>
      rename_i kk kv t1 t2
      simp only [foKind, Bool.and_eq_true] at hfo
      simp only [erase, Ty.MapType.injEq] at he
      obtain ⟨⟨_, h1m⟩, ⟨_, h2m⟩⟩ := count_map hm
      have hE : ∀ i T, (T = T0 i ∧ kf i = true) → foK (S.elemKind i) = true →
          KTyF ar S.paramKind TF (S.elemKind i) (erase T) :=
        fun i T ⟨h, hf⟩ hk => h ▸ hK.tys i hf ▸ hK.elems i hf hk
      have hE' : ∀ i T, (T = T0 i ∧ kf i = true) → erase T = TF i :=
        fun _ _ ⟨h, hf⟩ => h ▸ (hK.tys _ hf).symm
      have hkt := KTy.fo hE hE' ((hK.keys _ _ _).1 hkk) (KTyF.foK h1)
      refine .map (fun c => ?_) (fun x y hx => ?_) (fun x y hx => ?_) (ihd hfo.2 h2 he.2 h2m)
      · have := KTyF.bounded (ss := ss) (cs := cs) hkt h1 c
        rwa [erase_erase, erase_erase, he.1] at this
      · obtain ⟨⟨x', y'⟩, hb⟩ := mem_zip_of hx hl
        exact ihk _ _ _ _ hb hfo.1 h1 he.1 h1m
      · obtain ⟨⟨x', y'⟩, hb⟩ := mem_zip_of hx hl
        exact ihw _ _ _ _ hb hfo.2 h2 he.2 h2m
  | set t t' xs xs' hl _ _ ih =>
    intro hfo u ht he j m hm
    cases ht with
    | bag h => cases h
    | set h =>
      simp only [erase, Ty.SetType.injEq] at he
      obtain ⟨_, hum⟩ := count_set hm
      refine .set fun x hx => ?_
      obtain ⟨x', hb⟩ := mem_zip_of hx hl
      exact ih x x' hb hfo h he hum
  | prop => intro hfo t ht; cases ht with | bag h => cases h

/-- The keys of maps of each first-order kind are no more than the count of each type of the kind,
where the program counts it as finite. -/
theorem KindsTyped.bound (hO : O.Sound) {fs is fe ft} (hS : ValueCount.SortsInhabited ss cs) :
    ∀ kk, Fo S kk → ∀ t, KTyF ar S.paramKind TF kk t → erase t = t →
      keysInf (.Program fs cs ss is fe ft) t = true ∨
        KeyBound O (.Program fs cs ss is fe ft) (Dom (Rel O P N R E T0 S kk)) t := by
  intro kk ⟨A, hA, hk, _⟩ t ht he
  cases hc : bounded_count ss cs 1 (erase t) with
  | none => exact .inl (by simp [keysInf, hc])
  | some m =>
    refine .inr (ValueCount.keyBound_typed hO hS (fun v ⟨_, hv⟩ => ?_) hc)
    rw [he] at hc ⊢
    exact rel_typed hK hR hA hv hk ht he (count_of_bounded hc).choose_spec
end

end Inox.Encoded
