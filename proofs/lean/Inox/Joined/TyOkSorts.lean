/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.TyClosedCheck
import all Cpc.Logos
import all Cpc.LogosTerm
import all Cpc.Parser
import all Cpc.SmtEval
import all Cpc.SmtValueOrder
import all Logos.Parser.Core
import all Logos.Parser.Datatypes
import all Logos.Sexp
import all Inox.Semantics

@[expose] public section

/-!
# Types closed under the unfolding of the semantics, by sorts

`tyOkS` is a predicate on erased types that goes by their structure. The elements of its bags are of
`eqTy`, given sorts `E` whose fields have an equality. Its datatypes are at the instances `Ad`, or of
the sorts `okS` at any type arguments of `tyOkS`, which are of `eqTy` for the sorts `bagS` whose
fields hold bags of their type parameters. The sorts of `okS` have no equality of their own but for
those of `eqS`, whose equality evaluates at these arguments of `eqA` by a hypothesis of
`tyClosed_sorts`. `sortsOkB` checks that the fields of the sorts `okS` are of `tyOkP`, `tyOkS` with their type parameters, so their instances are
of `tyOkS` (`tyOkP_subst`), and `tyOkS` is closed under the unfolding of the semantics
(`tyClosed_sorts`).
-/

namespace Inox.Joined

open Inox.Semantics Inox.Local

section
variable (ss : List ADTSort) (E okS bagS eqS : List Id) (eqA : Ty → Bool) (Ad : List (Id × List Ty))

mutual
/-- Types without propositions, bit-vectors of no width or floating-point numbers of an invalid
format, with elements of bags of `eqTy`, and datatypes of the sorts `okS` at type arguments of
these types, of `eqTy` for the sorts `bagS`, or at the instances `Ad`. -/
def tyOkS : Ty → Bool
  | .PropType | .RefinementType _ _ _ | .SigmaType _ _ | .PiType _ _ => false
  | .BVType a w => HasTyOk ss (.BVType a w)
  | .FPType e s => HasTyOk ss (.FPType e s)
  | .TupleType ts => tysOkS ts
  | .SetType u => tyOkS u
  | .BagType u => tyOkS u && eqTy ss E true u
  | .MapType u w => tyOkS u && tyOkS w
  | .ADTType s ts => Ad.any (fun a => a.1 == s && tysBeq a.2 ts) ||
      (okS.contains s && sortArityEq ss s ts && (!sortEq ss s || (eqS.contains s && ts.all eqA)) &&
        tysOkS ts &&
        (!bagS.contains s || eqTys ss E true ts))
  | _ => true
/-- `tyOkS` of each type. -/
def tysOkS : List Ty → Bool
  | [] => true
  | t :: ts => tyOkS t && tysOkS ts
end

variable (tparams : List Id) (bg : Bool)

mutual
/-- `eqTy` of a type of a field, where the type parameters `tparams` are of `eqTy` if `bg`. -/
def eqTyP : Ty → Bool
  | .IntegerType | .BooleanType | .UnitType | .CharType | .RealType | .StringType
  | .BVType _ _ | .FPType _ _ | .RoundingModeType => true
  | .TypeParameter x => bg && tparams.contains x
  | .TupleType Ts => eqTysP Ts
  | .SetType T | .BagType T => eqTyP T
  | .MapType K V => eqTyP K && eqTyP V
  | .ADTType s ts => sortEq ss s || (decide (s ∈ E) && sortArity ss s ts && eqTysP ts)
  | _ => false
/-- `eqTyP` of each type. -/
def eqTysP : List Ty → Bool
  | [] => true
  | T :: Ts => eqTyP T && eqTysP Ts
end

mutual
/-- `tyOkS` of a type of a field, without the instances `Ad`, with the type parameters
`tparams`, of `eqTy` if `bg`. -/
def tyOkP : Ty → Bool
  | .TypeParameter x => tparams.contains x
  | .PropType | .RefinementType _ _ _ | .SigmaType _ _ | .PiType _ _ => false
  | .BVType a w => HasTyOk ss (.BVType a w)
  | .FPType e s => HasTyOk ss (.FPType e s)
  | .TupleType ts => tysOkP ts
  | .SetType u => tyOkP u
  | .BagType u => tyOkP u && eqTyP ss E tparams bg u
  | .MapType u w => tyOkP u && tyOkP w
  | .ADTType s ts => okS.contains s && sortArityEq ss s ts && !sortEq ss s && tysOkP ts &&
      (!bagS.contains s || eqTysP ss E tparams bg ts)
  | _ => true
/-- `tyOkP` of each type. -/
def tysOkP : List Ty → Bool
  | [] => true
  | t :: ts => tyOkP t && tysOkP ts
end
end

section
variable {ss : List ADTSort} {E okS bagS eqS : List Id} {eqA : Ty → Bool} {Ad : List (Id × List Ty)}
  {tparams : List Id} {bg : Bool} {σ : Id → Option Ty}

theorem tysOkS_mem : ∀ {ts : List Ty}, tysOkS ss E okS bagS eqS eqA Ad ts = true →
    ∀ t ∈ ts, tyOkS ss E okS bagS eqS eqA Ad t = true
  | [], _, _, ht => by cases ht
  | t :: ts, h, u, hu => by
    simp only [tysOkS, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hu with rfl | hu
    · exact h.1
    · exact tysOkS_mem h.2 u hu

theorem erase_all_self_mem : ∀ {ts : List Ty}, erase_all ts = ts → ∀ t ∈ ts, erase t = t
  | [], _, _, ht => by cases ht
  | t :: ts, h, u, hu => by
    simp only [erase_all, List.cons.injEq] at h
    rcases List.mem_cons.mp hu with rfl | hu
    · exact h.1
    · exact erase_all_self_mem h.2 u hu

theorem tsubsts_length : ∀ ts : List Ty, (tsubsts σ ts).length = ts.length
  | [] => rfl
  | _ :: ts => by simp [tsubsts, tsubsts_length ts]

theorem sortArityEq_len {s : Id} {ts us : List Ty} (h : ts.length = us.length) :
    sortArityEq ss s ts = sortArityEq ss s us := by
  unfold sortArityEq; rw [h]

/-- What a substitution gives the type parameters `tparams`: erased types of `tyOkS`, of `eqTy`
if `bg`. -/
def ParamsOk (ss : List ADTSort) (E okS bagS eqS : List Id) (eqA : Ty → Bool) (Ad : List (Id × List Ty)) (tparams : List Id)
    (bg : Bool) (σ : Id → Option Ty) : Prop :=
  ∀ x, tparams.contains x = true → ∃ v, σ x = some v ∧ erase v = v ∧
    tyOkS ss E okS bagS eqS eqA Ad v = true ∧ (bg = true → eqTy ss E true v = true)

mutual
theorem eqTyP_subst (hσ : ParamsOk ss E okS bagS eqS eqA Ad tparams bg σ) : ∀ {u : Ty},
    eqTyP ss E tparams bg u = true → eqTy ss E true (erase (tsubst σ u)) = true
  | .TypeParameter x, h => by
    simp only [eqTyP, Bool.and_eq_true] at h
    obtain ⟨v, hv, he, -, hb⟩ := hσ x h.2
    simp only [tsubst, hv, he]
    exact hb h.1
  | .TupleType Ts, h => by
    simp only [eqTyP] at h
    simp only [tsubst, erase, eqTy]
    exact eqTysP_subst hσ h
  | .SetType T, h => by
    simp only [eqTyP] at h
    simp only [tsubst, erase, eqTy, Bool.true_and]
    exact eqTyP_subst hσ h
  | .BagType T, h => by
    simp only [eqTyP] at h
    simp only [tsubst, erase, eqTy]
    exact eqTyP_subst hσ h
  | .MapType K V, h => by
    simp only [eqTyP, Bool.and_eq_true] at h
    simp only [tsubst, erase, eqTy, Bool.true_and, Bool.and_eq_true]
    exact ⟨eqTyP_subst hσ h.1, eqTyP_subst hσ h.2⟩
  | .ADTType s ts, h => by
    simp only [eqTyP, Bool.or_eq_true, Bool.and_eq_true] at h
    simp only [tsubst, erase, eqTy, Bool.true_and, Bool.or_eq_true, Bool.and_eq_true]
    rcases h with h | ⟨⟨hE, ha⟩, ht⟩
    · exact .inl h
    · refine .inr ⟨⟨hE, ?_⟩, eqTysP_subst hσ ht⟩
      unfold sortArity at ha ⊢
      split <;> simp_all [erase_all_len, tsubsts_length]
  | .IntegerType, _ | .BooleanType, _ | .UnitType, _ | .CharType, _ | .RealType, _
  | .StringType, _ | .BVType _ _, _ | .FPType _ _, _ | .RoundingModeType, _ => by
    simp [tsubst, erase, eqTy]
  | .FunctionType _ _, h | .PropType, h | .RefinementType _ _ _, h | .SigmaType _ _, h
  | .PiType _ _, h => by simp [eqTyP] at h
theorem eqTysP_subst (hσ : ParamsOk ss E okS bagS eqS eqA Ad tparams bg σ) : ∀ {us : List Ty},
    eqTysP ss E tparams bg us = true → eqTys ss E true (erase_all (tsubsts σ us)) = true
  | [], _ => rfl
  | u :: us, h => by
    simp only [eqTysP, Bool.and_eq_true] at h
    simp only [tsubsts, erase_all, eqTys, Bool.and_eq_true]
    exact ⟨eqTyP_subst hσ h.1, eqTysP_subst hσ h.2⟩
end

mutual
/-- **The instances of a type of a field of `tyOkP` are of `tyOkS`**, at type arguments of
`ParamsOk`. -/
theorem tyOkP_subst (hσ : ParamsOk ss E okS bagS eqS eqA Ad tparams bg σ) : ∀ {F : Ty},
    tyOkP ss E okS bagS tparams bg F = true → tyOkS ss E okS bagS eqS eqA Ad (erase (tsubst σ F)) = true
  | .TypeParameter x, h => by
    simp only [tyOkP] at h
    obtain ⟨v, hv, he, ho, -⟩ := hσ x h
    simp only [tsubst, hv, he]
    exact ho
  | .TupleType ts, h => by
    simp only [tyOkP] at h
    simp only [tsubst, erase, tyOkS]
    exact tysOkP_subst hσ h
  | .SetType u, h => by
    simp only [tyOkP] at h
    simp only [tsubst, erase, tyOkS]
    exact tyOkP_subst hσ h
  | .BagType u, h => by
    simp only [tyOkP, Bool.and_eq_true] at h
    simp only [tsubst, erase, tyOkS, Bool.and_eq_true]
    exact ⟨tyOkP_subst hσ h.1, eqTyP_subst hσ h.2⟩
  | .MapType u w, h => by
    simp only [tyOkP, Bool.and_eq_true] at h
    simp only [tsubst, erase, tyOkS, Bool.and_eq_true]
    exact ⟨tyOkP_subst hσ h.1, tyOkP_subst hσ h.2⟩
  | .ADTType s ts, h => by
    simp only [tyOkP, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
    obtain ⟨⟨⟨⟨hs, har⟩, hse⟩, hts⟩, hb⟩ := h
    simp only [tsubst, erase, tyOkS, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true']
    refine .inr ⟨⟨⟨⟨hs, ?_⟩, .inl hse⟩, tysOkP_subst hσ hts⟩, ?_⟩
    · rw [sortArityEq_len (ts := erase_all (tsubsts σ ts)) (us := ts)
        (by rw [erase_all_len, tsubsts_length])]; exact har
    · rcases hb with hb | hb
      · exact .inl hb
      · exact .inr (eqTysP_subst hσ hb)
  | .FunctionType _ _, _ => by simp [tsubst, erase, tyOkS]
  | .BVType _ _, h | .FPType _ _, h => by simpa [tsubst, erase, tyOkS, tyOkP] using h
  | .IntegerType, _ | .BooleanType, _ | .UnitType, _ | .CharType, _ | .RealType, _
  | .StringType, _ | .RoundingModeType, _ => by simp [tsubst, erase, tyOkS]
  | .PropType, h | .RefinementType _ _ _, h | .SigmaType _ _, h | .PiType _ _, h => by
    simp [tyOkP] at h
theorem tysOkP_subst (hσ : ParamsOk ss E okS bagS eqS eqA Ad tparams bg σ) : ∀ {ts : List Ty},
    tysOkP ss E okS bagS tparams bg ts = true →
      tysOkS ss E okS bagS eqS eqA Ad (erase_all (tsubsts σ ts)) = true
  | [], _ => rfl
  | t :: ts, h => by
    simp only [tysOkP, Bool.and_eq_true] at h
    simp only [tsubsts, erase_all, tysOkS, Bool.and_eq_true]
    exact ⟨tyOkP_subst hσ h.1, tysOkP_subst hσ h.2⟩
end

/-- Whether the fields of the constructors of the sorts `okS` are of `tyOkP`, with the type
parameters of their sorts, of `eqTy` for the sorts `bagS`. -/
def sortsOkB (P : Program) (okS bagS : List Id) : Bool :=
  okS.all fun s => match lookup_sort (pSs P) s with
    | .Ok (.Sort _ tparams _ _) => (pCs P).all fun
      | .Constructor _ s' fs => s' != s || (param_types fs).all fun F =>
        tyOkP (pSs P) (progEqS P) okS bagS tparams (bagS.contains s) (erase F)
    | _ => false

/-- Whether the instances `Ad` are of the arity of their sorts, and the fields of the constructors
of these sorts at these instances are of `tyOkS`. -/
def adtsOkS (P : Program) (okS bagS eqS : List Id) (eqA : Ty → Bool) (Ad : List (Id × List Ty)) : Bool :=
  Ad.all fun a => sortArityEq (pSs P) a.1 a.2 && (pCs P).all fun
    | .Constructor _ s' fs => s' != a.1 || match lookup_sort (pSs P) a.1 with
      | .Ok (.Sort _ tparams _ _) => (param_types fs).all fun F =>
        tyOkS (pSs P) (progEqS P) okS bagS eqS eqA Ad (erase (esubst (fun x => (tparams.zip a.2).lookup x) F))
      | _ => true

theorem lookup_zip_contains {x : Id} : ∀ {tparams : List Id} {ts : List Ty},
    tparams.contains x = true → tparams.length = ts.length →
      ∃ v, (tparams.zip ts).lookup x = some v ∧ v ∈ ts
  | [], _, h, _ => by simp at h
  | _ :: _, [], _, hl => by simp at hl
  | y :: tparams, t :: ts, h, hl => by
    by_cases hx : x = y
    · subst hx; exact ⟨t, by simp, List.mem_cons_self⟩
    · simp only [List.contains_cons, Bool.or_eq_true, beq_iff_eq, hx, false_or] at h
      obtain ⟨v, hv, hm⟩ := lookup_zip_contains h (by simpa using hl)
      refine ⟨v, ?_, List.mem_cons_of_mem _ hm⟩
      have hb : (x == y) = false := by simpa using hx
      simp [List.lookup_cons, hb, hv]

/-- **`tyOkS`, of erased types, is closed under the unfolding of the semantics** where the sorts
`okS` and the instances `Ad` check, and those of `Ad` with an equality of their own have one that
evaluates, with instances of `G`. -/
theorem tyClosed_sorts {P : Program} {G : List Inst} (hG : InstsHold P G)
    (hs : sortsOkB P okS bagS = true) (ha : adtsOkS P okS bagS eqS eqA Ad = true)
    (he : adtsEqB P G Ad = true)
    (heqS : ∀ s ts, eqS.contains s = true → ts.all eqA = true → sortEq (pSs P) s = true →
      tysOkS (pSs P) (progEqS P) okS bagS eqS eqA Ad ts = true ∧ erase_all ts = ts → ∀ c Fs,
        ctorTys (pCs P) (pSs P) s ts c = some Fs → EqEv P s ts Fs) :
    TyClosed P (fun T => tyOkS (pSs P) (progEqS P) okS bagS eqS eqA Ad T = true ∧ erase T = T) where
  prop h := by simp [tyOkS] at h
  bv a w h := by simpa [tyOkS] using h.1
  fp e s h := by simpa [tyOkS] using h.1
  tuple ts h t ht := by
    obtain ⟨h1, h2⟩ := h
    simp only [tyOkS, erase, Ty.TupleType.injEq] at h1 h2
    exact ⟨tysOkS_mem h1 t ht, erase_all_self_mem h2 t ht⟩
  set u h := by
    obtain ⟨h1, h2⟩ := h
    simp only [tyOkS, erase, Ty.SetType.injEq] at h1 h2
    exact ⟨h1, h2⟩
  bag u h := by
    obtain ⟨h1, h2⟩ := h
    simp only [tyOkS, erase, Ty.BagType.injEq, Bool.and_eq_true] at h1 h2
    exact ⟨⟨h1.1, h2⟩, h1.2⟩
  map u w h := by
    obtain ⟨h1, h2⟩ := h
    simp only [tyOkS, erase, Ty.MapType.injEq, Bool.and_eq_true] at h1 h2
    exact ⟨⟨h1.1, h2.1⟩, ⟨h1.2, h2.2⟩⟩
  adt s ts h := by
    obtain ⟨h1, h2⟩ := h
    simp only [erase, Ty.ADTType.injEq, true_and] at h2
    simp only [tyOkS, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', List.any_eq_true,
      beq_iff_eq] at h1
    rcases h1 with ⟨⟨s', ts'⟩, hm, rfl, hb⟩ | ⟨⟨⟨⟨hok, har⟩, hse⟩, hts⟩, hbg⟩
    · cases tysBeq_eq _ _ hb
      simp only [adtsOkS, List.all_eq_true, Bool.and_eq_true] at ha
      obtain ⟨har, hcs⟩ := ha _ hm
      refine ⟨har, fun c Fs hc => ⟨?_, fun hse => eqEv_of_check hG he _ _ hm hse c Fs hc⟩⟩
      unfold ctorTys at hc
      split at hc
      · next fs0 c0 s0 tparams inv eq0 hl hls =>
        split at hc
        · next hst =>
          cases hc
          simp only [Bool.and_eq_true, beq_iff_eq] at hst
          have := hcs _ (lookupCtor_mem hl)
          simp only [hst.1, bne_self_eq_false, hls, Bool.false_or, List.all_eq_true] at this
          intro F hF
          obtain ⟨F0, hF0, rfl⟩ := List.mem_map.1 hF
          exact ⟨this F0 hF0, erase_erase _⟩
        · cases hc
      · cases hc
    · refine ⟨har, fun c Fs hc => ⟨?_, fun h => hse.elim (fun h' => by rw [h'] at h; cases h)
        fun hq => heqS s ts hq.1 hq.2 h ⟨hts, h2⟩ c Fs hc⟩⟩
      unfold ctorTys at hc
      split at hc
      · next fs0 c0 s0 tparams inv eq0 hl hls =>
        split at hc
        · next hst =>
          cases hc
          simp only [Bool.and_eq_true, beq_iff_eq] at hst
          simp only [sortsOkB, List.all_eq_true] at hs
          have := hs s (List.contains_iff_mem.1 hok)
          simp only [hls, List.all_eq_true] at this
          have := this _ (lookupCtor_mem hl)
          simp only [hst.1, bne_self_eq_false, Bool.false_or, List.all_eq_true] at this
          intro F hF
          obtain ⟨F0, hF0, rfl⟩ := List.mem_map.1 hF
          refine ⟨?_, erase_erase _⟩
          have hσ : ParamsOk (pSs P) (progEqS P) okS bagS eqS eqA Ad tparams (bagS.contains s)
              (fun x => (tparams.zip ts).lookup x) := fun x hx => by
            obtain ⟨v, hv, hmv⟩ := lookup_zip_contains hx (by simpa using hst.2)
            refine ⟨v, hv, erase_all_self_mem h2 v hmv, tysOkS_mem hts v hmv, fun hb => ?_⟩
            rcases hbg with hbg | hbg
            · rw [hb] at hbg; cases hbg
            · exact eqTys_mem hbg hmv
          exact tyOkP_subst hσ (this F0 hF0)
        · cases hc
      · cases hc

end

/-! ## The instances that types unfold to -/

mutual
/-- The instances of sorts of the datatypes in a type, outside of function types. -/
def adsOf : Ty → List (Id × List Ty)
  | .TupleType ts => adsOfs ts
  | .SetType u | .BagType u => adsOf u
  | .MapType u w => adsOf u ++ adsOf w
  | .ADTType s ts => (s, ts) :: adsOfs ts
  | _ => []
/-- `adsOf` of each type. -/
def adsOfs : List Ty → List (Id × List Ty)
  | [] => []
  | t :: ts => adsOf t ++ adsOfs ts
end

/-- Whether the instance `a` is one of `l`. -/
def adMem (a : Id × List Ty) (l : List (Id × List Ty)) : Bool := l.any fun b => b.1 == a.1 && tysBeq b.2 a.2

/-- The instances of the datatypes of the fields of the constructors of the sort `a.1` at `a.2`. -/
def fieldAds (ss : List ADTSort) (cs : List Constructor) (a : Id × List Ty) : List (Id × List Ty) :=
  match lookup_sort ss a.1 with
  | .Ok (.Sort _ tparams _ _) => cs.flatMap fun
    | .Constructor _ s' fs => if s' == a.1 then (param_types fs).flatMap fun F =>
        adsOf (erase (esubst (fun x => (tparams.zip a.2).lookup x) F)) else []
  | _ => []

/-- Adds to the instances `Ad`, `k` times, those that `need` asks for among `todo`, then among the
datatypes of their fields. What comes out is checked (`adtsOkS`). -/
def closeAds (ss : List ADTSort) (cs : List Constructor) (need : Id × List Ty → Bool) :
    Nat → List (Id × List Ty) → List (Id × List Ty) → List (Id × List Ty)
  | 0, Ad, _ => Ad
  | k + 1, Ad, todo =>
    let new := todo.foldl (fun l a => if need a && !adMem a Ad && !adMem a l then l ++ [a] else l) []
    if new.isEmpty then Ad else closeAds ss cs need k (Ad ++ new) (new.flatMap (fieldAds ss cs))

theorem mem_closeAds {ss : List ADTSort} {cs : List Constructor} {need : Id × List Ty → Bool} {a : Id × List Ty} :
    ∀ {k : Nat} {Ad todo : List (Id × List Ty)}, a ∈ Ad → a ∈ closeAds ss cs need k Ad todo
  | 0, _, _, h => h
  | k + 1, Ad, todo, h => by
    simp only [closeAds]
    split
    · exact h
    · exact mem_closeAds (List.mem_append_left _ h)

/-- The instances `Ad`, with those that the types `ts` and the fields of these instances need to be
of `tyOkS`, up to a bound. -/
def adsFor (ss : List ADTSort) (cs : List Constructor) (okS bagS eqS : List Id) (eqA : Ty → Bool) (Ad : List (Id × List Ty))
    (ts : List Ty) : List (Id × List Ty) :=
  closeAds ss cs (fun a => !tyOkS ss (eqSorts cs ss true) okS bagS eqS eqA [] (.ADTType a.1 a.2))
    (ss.length * (Ad.length + ts.length + 1) + 8) Ad (Ad.flatMap (fieldAds ss cs) ++ adsOfs ts)

theorem mem_adsFor {ss : List ADTSort} {cs : List Constructor} {okS bagS eqS : List Id} {eqA : Ty → Bool} {Ad : List (Id × List Ty)}
    {ts : List Ty} {a : Id × List Ty} (h : a ∈ Ad) : a ∈ adsFor ss cs okS bagS eqS eqA Ad ts :=
  mem_closeAds h

end Inox.Joined
