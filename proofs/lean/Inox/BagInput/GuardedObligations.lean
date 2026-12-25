/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.BagInput.GuardQuery
public import Inox.Joined.CollsAsk
public import Inox.Joined.EqAlikeOf
public import Inox.Joined.CollsNA
import all Inox.Semantics

@[expose] public section

/-!
# What the guarded interpretations ask of collections

Where the equality of values of two programs agrees, so do the distinct values of the one and of the other, so that
what `Ask.admitted` asks of the collections of the one, `Ask.colls` asks of those of the other
(`Ask.colls_of_admitted_alike`). The programs of the input with any interpretations and with their stand-ins have the
constructors and the sorts of the input, so where no sort has an equality of its own (`sortsNoEq`, which `guardNoFn`
asks), their equalities of values agree (`eqAlike_inputs`). The values of types without functions nor
propositions (`plainTy`), of sorts whose constructors carry none either (`plainSorts`), hold no closures
(`noCloV_of_tcva`), so neither do those of the variables of an input that `varsPlain` accepts (`noCloV_input`).
-/

namespace Inox.BagInput

open Inox.Semantics Inox.Bridge Inox.Joined

section
variable {O : Oracle} {P Pe : Program}

/-- Where the equality of values of `P` and that of `Pe` agree, so do their distinct values. -/
theorem distinct_values_of_alike (hO : O.SoundRest) (hEq : EqAlike O P Pe) (n : Int) :
    ∀ xs, distinct_values O P n xs = distinct_values O Pe n xs
  | [] => by simp only [distinct_values]
  | x :: xs => by
    have he : O.value_eq P n = O.value_eq Pe n := funext fun a => funext fun b => hEq n a b
    have hs : O.set_contains P n = O.set_contains Pe n := by
      rw [(Intended.soundRest_lists hO P n).2.1, (Intended.soundRest_lists hO Pe n).2.1, he]
    simp only [distinct_values, hs, distinct_values_of_alike hO hEq n xs]

/-- What `Ask.admitted` asks of the collections of `P`, `Ask.colls` asks of those of `Pe`, where their constructors,
their sorts and their equalities of values agree. -/
theorem Ask.colls_of_admitted_alike (hO : O.SoundRest) (hEq : EqAlike O P Pe) (hc : pCs P = pCs Pe)
    (hs : pSs P = pSs Pe) {T : Ty} {v : Value} (h : Ask.admitted O P T v) : Ask.colls O Pe T v := by
  cases T
  case SetType T =>
    show Ask.admitted O Pe (.SetType T) v
    cases v
    case SetV t xs =>
      obtain ⟨n, h⟩ := h
      show ∃ n, distinct_values O Pe n xs = .Ok true
      exact ⟨n, by rwa [← distinct_values_of_alike hO hEq]⟩
    all_goals trivial
  case BagType T =>
    show Ask.admitted O Pe (.BagType T) v
    cases v
    case BagV t xs =>
      obtain ⟨he, hk, n, h⟩ := h
      show eqTy (pSs Pe) (eqSorts (pCs Pe) (pSs Pe) true) true (erase T) = true ∧
        (∀ x k, BagEntry.BagEntry x k ∈ xs → 0 < k) ∧ ∃ n, distinct_values O Pe n (bag_elems xs) = .Ok true
      exact ⟨by rwa [← hc, ← hs], hk, n, by rwa [← distinct_values_of_alike hO hEq]⟩
    all_goals trivial
  case MapType K V =>
    show Ask.admitted O Pe (.MapType K V) v
    cases v
    case MapV kt vt xs d =>
      obtain ⟨n, h⟩ := h
      show ∃ n, distinct_values O Pe n (map_keys xs) = .Ok true
      exact ⟨n, by rwa [← distinct_values_of_alike hO hEq]⟩
    all_goals trivial
  all_goals trivial

end

/-- `sortsNoEq` is `noEqs` of the sorts. -/
theorem noEqs_of_sortsNoEq {R : InputRead} (h : sortsNoEq R = true) : noEqs R.sorts = true := h

/-- The programs of the input with any interpretations, or with their stand-ins, have the constructors and the sorts of
the input. -/
theorem pCs_program (R : InputRead) : pCs R.program = R.ctors := by
  unfold InputRead.program; rfl

theorem pSs_program (R : InputRead) : pSs R.program = R.sorts := by
  unfold InputRead.program; rfl

theorem pCs_standInProgram (R : InputRead) : pCs (standInProgram R) = R.ctors := rfl

theorem pSs_standInProgram (R : InputRead) : pSs (standInProgram R) = R.sorts := rfl

/-- Where no sort of the input has an equality of its own, the equalities of values of any two programs with its
constructors and its sorts agree: those of the input with any interpretations, and with their stand-ins. -/
theorem eqAlike_inputs {O : Oracle} (hO : O.SoundRest) {R : InputRead} (h : sortsNoEq R = true) {P Pe : Program}
    (hc : pCs P = R.ctors) (hs : pSs P = R.sorts) (hc' : pCs Pe = R.ctors) (hs' : pSs Pe = R.sorts) :
    EqAlike O P Pe :=
  eqAlike_of_noEqs hO (hc.trans hc'.symm) (hs.trans hs'.symm) (by rw [hs]; exact noEqs_of_sortsNoEq h)

/-- **What `Ask.admitted` asks of the collections of the program of the input with interpretations, `Ask.colls` asks
of those of the program of any stand-ins**, where no sort has an equality of its own. This is `hAd` of `hq_of_parts`
at `Ask.colls O (standInProgram _)`. -/
theorem colls_standIn_of_admitted {O : Oracle} (hO : O.SoundRest) {R0 : InputRead} (h : sortsNoEq R0 = true)
    (is is' : List Interpretation) (T : Ty) (v : Value)
    (hv : Ask.admitted O ({ R0 with interps := is } : InputRead).program T v) :
    Ask.colls O (standInProgram { R0 with interps := is' }) T v :=
  Ask.colls_of_admitted_alike hO
    (eqAlike_inputs hO (R := { R0 with interps := is }) h (pCs_program _) (pSs_program _)
      (pCs_standInProgram { R0 with interps := is' }) (pSs_standInProgram _))
    ((pCs_program _).trans (pCs_standInProgram _).symm) ((pSs_program _).trans (pSs_standInProgram _).symm) hv

section PlainTy
variable {F : Id → Bool}

mutual
theorem plainTy_tsubst {σ : Id → Option Ty} (hσ : ∀ x u, σ x = some u → plainTy F u = true) :
    ∀ T, plainTy F T = true → plainTy F (Inox.Local.tsubst σ T) = true
  | .TypeParameter x, _ => by
    simp only [Inox.Local.tsubst]
    cases h : σ x with
    | none => rfl
    | some u => exact hσ x u h
  | .TupleType Ts, h => by
    simp only [plainTy] at h; simp only [Inox.Local.tsubst, plainTy]; exact plainTys_tsubsts hσ Ts h
  | .SetType T, h => by
    simp only [plainTy] at h; simp only [Inox.Local.tsubst, plainTy]; exact plainTy_tsubst hσ T h
  | .BagType T, h => by
    simp only [plainTy] at h; simp only [Inox.Local.tsubst, plainTy]; exact plainTy_tsubst hσ T h
  | .MapType K W, h => by
    simp only [plainTy, Bool.and_eq_true] at h
    simp only [Inox.Local.tsubst, plainTy, Bool.and_eq_true]
    exact ⟨plainTy_tsubst hσ K h.1, plainTy_tsubst hσ W h.2⟩
  | .ADTType s tps, h => by
    simp only [plainTy, Bool.and_eq_true] at h
    simp only [Inox.Local.tsubst, plainTy, Bool.and_eq_true]
    exact ⟨h.1, plainTys_tsubsts hσ tps h.2⟩
  | .RefinementType _ _ _, h => by simpa only [Inox.Local.tsubst] using h
  | .IntegerType, _ | .BooleanType, _ | .UnitType, _ | .CharType, _ | .RealType, _
  | .StringType, _ | .BVType _ _, _ | .FPType _ _, _ | .RoundingModeType, _ => rfl
  | .FunctionType _ _, h | .PropType, h | .PiType _ _, h | .SigmaType _ _, h => by simp [plainTy] at h

theorem plainTys_tsubsts {σ : Id → Option Ty} (hσ : ∀ x u, σ x = some u → plainTy F u = true) :
    ∀ Ts, plainTys F Ts = true → plainTys F (Inox.Local.tsubsts σ Ts) = true
  | [], _ => rfl
  | T :: Ts, h => by
    simp only [plainTys, Bool.and_eq_true] at h
    simp only [Inox.Local.tsubsts, plainTys, Bool.and_eq_true]
    exact ⟨plainTy_tsubst hσ T h.1, plainTys_tsubsts hσ Ts h.2⟩
end

mutual
theorem plainTy_erase : ∀ {T : Ty}, plainTy F T = true → plainTy F (erase T) = true
  | .IntegerType, h | .BooleanType, h | .UnitType, h | .CharType, h | .RealType, h
  | .StringType, h | .BVType _ _, h | .FPType _ _, h | .RoundingModeType, h
  | .TypeParameter _, h => by simpa [erase] using h
  | .TupleType Ts, h => by simp only [plainTy, erase] at h ⊢; exact plainTys_erase h
  | .SetType T, h => by simp only [plainTy, erase] at h ⊢; exact plainTy_erase h
  | .BagType T, h => by simp only [plainTy, erase] at h ⊢; exact plainTy_erase h
  | .MapType K W, h => by
    simp only [plainTy, erase, Bool.and_eq_true] at h ⊢; exact ⟨plainTy_erase h.1, plainTy_erase h.2⟩
  | .ADTType s tps, h => by
    simp only [plainTy, erase, Bool.and_eq_true] at h ⊢; exact ⟨h.1, plainTys_erase h.2⟩
  | .RefinementType _ T _, h => by simp only [plainTy, erase] at h ⊢; exact plainTy_erase h
  | .FunctionType _ _, h | .PropType, h | .PiType _ _, h | .SigmaType _ _, h => by simp [plainTy] at h
theorem plainTys_erase : ∀ {Ts : List Ty}, plainTys F Ts = true → plainTys F (erase_all Ts) = true
  | [], _ => rfl
  | T :: Ts, h => by
    simp only [plainTys, Bool.and_eq_true] at h
    simp only [plainTys, erase_all, Bool.and_eq_true]
    exact ⟨plainTy_erase h.1, plainTys_erase h.2⟩
end

theorem plainTys_all : ∀ {Ts : List Ty}, plainTys F Ts = true ↔ ∀ T ∈ Ts, plainTy F T = true
  | [] => by simp [plainTys]
  | T :: Ts => by simp [plainTys, plainTys_all (Ts := Ts)]

theorem lookup_zip_plainTy : ∀ {tparams : List Id} {tps : List Ty} {x : Id} {u : Ty},
    plainTys F tps = true → (tparams.zip tps).lookup x = some u → plainTy F u = true
  | [], _, _, _, _, h => by simp at h
  | _ :: _, [], _, _, _, h => by simp at h
  | y :: ys, t :: ts, x, u, ht, h => by
    simp only [plainTys, Bool.and_eq_true] at ht
    simp only [List.zip_cons_cons, List.lookup] at h
    split at h
    · cases h; exact ht.1
    · exact lookup_zip_plainTy ht.2 h

end PlainTy

/-- The fields of a constructor of a sort whose constructors carry no environments, at types without any, are of
types without any. -/
theorem ctorTys_plainTys {cs : List Constructor} {ss : List ADTSort} {A : List Id} (hA : plainSorts cs A = true)
    {s : Id} {tps : List Ty} {c : Id} {Fs : List Ty} (hF : ctorTys cs ss s tps c = some Fs)
    (hT : plainTy A.contains (.ADTType s tps) = true) : plainTys A.contains (erase_all Fs) = true := by
  simp only [plainTy, Bool.and_eq_true] at hT
  obtain ⟨hs, ht⟩ := hT
  match hk : lookup_ctor cs c, hsr : lookup_sort ss s with
  | .Ok (.Constructor c' s' fl), .Ok (.Sort nm tparams inv eqf) =>
    simp only [ctorTys, hk, hsr] at hF
    split at hF
    · rename_i hss
      cases hF
      simp only [Bool.and_eq_true, beq_iff_eq] at hss
      replace hss := hss.1
      have hm := lookup_ctor_mem' hk
      have := List.all_eq_true.mp hA _ hm
      simp only [hss, hs, Bool.not_true, Bool.false_or] at this
      refine plainTys_erase (plainTys_all.mpr fun T hT' => ?_)
      obtain ⟨U, hU, rfl⟩ := List.mem_map.mp hT'
      exact plainTy_tsubst (fun x u h => lookup_zip_plainTy ht h) _
        (plainTy_erase (plainTys_all.mp this U hU))
    · cases hF
  | .Ok (.Constructor ..), .Stuck | .Ok (.Constructor ..), .OutOfFuel
  | .Stuck, _ | .OutOfFuel, _ => simp [ctorTys, hk, hsr] at hF

theorem noCloV_of_baseV : ∀ {T : Ty} {v : Value}, baseV T v = true → noCloV v = true := by
  intro T v h
  cases v <;> first | (simp [noCloV]; done) | (cases T <;> simp [baseV] at h)

section
variable {A : Ask} {P : Program} {Fl : List Id} (hA : plainSorts (pCs P) Fl = true)
include hA
-- the mutual theorems use `hA` through `noCloV_of_tcva`, which the linter doesn't see
set_option linter.unusedSectionVars false

mutual
/-- **Values of types without functions nor propositions hold no closures**, where the sorts of their data have
constructors that carry none. -/
theorem noCloV_of_tcva : ∀ {T : Ty} {v : Value}, TCVA A P T v → plainTy Fl.contains T = true → noCloV v = true
  | _, _, .base h, _ => noCloV_of_baseV h
  | _, _, .tuple h, hT => by
    simp only [plainTy] at hT
    simp only [noCloV]; exact noCloVs_of_tcvla h hT
  | _, _, .adt hF h _ _ (hA := _), hT => by
    simp only [noCloV]; exact noCloVs_of_tcvla h (ctorTys_plainTys hA hF hT)
  | _, _, .prop .., hT => by simp [plainTy] at hT
  | _, _, .set h _ (hA := _), hT => by
    simp only [plainTy] at hT
    simp only [noCloV]; exact noCloVs_of_tcvea h hT
  | _, _, .bag h _ (hA := _), hT => by
    simp only [plainTy] at hT
    simp only [noCloV]; exact noCloBs_of_tcvba h hT
  | _, _, .map h hd _ (hA := _), hT => by
    simp only [plainTy, Bool.and_eq_true] at hT
    simp only [noCloV, Bool.and_eq_true]
    exact ⟨noCloMs_of_tcvma h hT.1 hT.2, noCloV_of_tcva hd hT.2⟩
  | _, _, .refine h, hT => by
    simp only [plainTy] at hT
    exact noCloV_of_tcva h hT
  | _, _, .clo (hA := _) .., hT => by simp [plainTy] at hT
theorem noCloVs_of_tcvla : ∀ {Ts : List Ty} {xs : List Value}, TCVLA A P Ts xs → plainTys Fl.contains Ts = true →
    noCloVs xs = true
  | _, _, .nil, _ => rfl
  | _, _, .cons h t, hT => by
    simp only [plainTys, Bool.and_eq_true] at hT
    simp only [noCloVs, Bool.and_eq_true]
    exact ⟨noCloV_of_tcva h hT.1, noCloVs_of_tcvla t hT.2⟩
theorem noCloVs_of_tcvea : ∀ {T : Ty} {xs : List Value}, TCVEA A P T xs → plainTy Fl.contains T = true →
    noCloVs xs = true
  | _, _, .nil, _ => rfl
  | _, _, .cons h t, hT => by
    simp only [noCloVs, Bool.and_eq_true]
    exact ⟨noCloV_of_tcva h hT, noCloVs_of_tcvea t hT⟩
theorem noCloBs_of_tcvba : ∀ {T : Ty} {xs : List BagEntry}, TCVBA A P T xs → plainTy Fl.contains T = true →
    noCloBs xs = true
  | _, _, .nil, _ => rfl
  | _, _, .cons h t, hT => by
    simp only [noCloBs, Bool.and_eq_true]
    exact ⟨noCloV_of_tcva h hT, noCloBs_of_tcvba t hT⟩
theorem noCloMs_of_tcvma : ∀ {K V : Ty} {xs : List MapEntry}, TCVMA A P K V xs → plainTy Fl.contains K = true →
    plainTy Fl.contains V = true → noCloMs xs = true
  | _, _, _, .nil, _, _ => rfl
  | _, _, _, .cons h hv t, hK, hV => by
    simp only [noCloMs, Bool.and_eq_true]
    exact ⟨⟨noCloV_of_tcva h hK, noCloV_of_tcva hv hV⟩, noCloMs_of_tcvma t hK hV⟩
end

end

/-- **The values of the variables of an input that `varsPlain` accepts hold no closures**, in any program with its
constructors. This is `hnc` of `hq_of_parts`. -/
theorem noCloV_input {O : Oracle} {R0 : InputRead} (h : varsPlain R0 = true) {P : Program} (hc : pCs P = R0.ctors)
    (is : List Interpretation) :
    ∀ p ∈ R0.vars, ∀ v, TCV O P (erase (({ R0 with interps := is } : InputRead).tyOf p.1 p.2)) v → noCloV v = true :=
  fun p hp v hv => noCloV_of_tcva (by rw [hc]; exact fnFreeOf_sorts _) hv
    (plainTy_erase (varsPlain_spec h (List.mem_map.2 ⟨p, hp, rfl⟩)))

end Inox.BagInput
