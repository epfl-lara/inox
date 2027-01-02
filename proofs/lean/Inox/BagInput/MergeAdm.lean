/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.BagInput.EncodedAdmits
public import Inox.BagInput.FnsForward
public import Inox.BagInput.MergeFn
public import Inox.BagInput.Owned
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
# The oracle of the encoded input admits the merges of maps

The interpretations of the uninterpreted functions of the encoded input that are merges of maps are typed under the
oracle `varOracle`, which admits them (`mergeAdm_encoded`): merges are functions of the input that encode to
themselves.
-/

namespace Inox.BagInput

open Inox.Semantics Inox.Bags Inox.Typing Inox.Encoded Inox.Input Inox.Joined Inox.BagInput.MergeTyped

section
variable {O : Oracle} {L : BagLink} {C : Coverage} {R0 Re : InputRead}

theorem paramTyOk_key {S : CSig} {t : Ty} (ht : MergeTyped.keyTy t = true) : paramTyOk S t = true := by
  cases t <;> simp_all [MergeTyped.keyTy, paramTyOk]

theorem keyOkK_key {K : Inox.Encoded.EncCfg} {ar : Id → Option Nat} {pk : Inox.Encoded.Kind}
    {t : Ty} (ht : MergeTyped.keyTy t = true) : keyOkK K ar pk (fun _ => true) t = true := by
  cases t <;> simp_all [MergeTyped.keyTy, keyOkK]

/-- The types of keys and values of merges, other than primitive types and type parameters, that the
check of functions of the input takes: plain first-order types of the input (`PlainTy.plainTy`,
`FoTy`) that are their own encodings, mention no bag and whose sorts have the arities of the
signature and the type arguments of its sorts (`keyOkC`). -/
def mergeWide (C : Coverage) (R0 : InputRead) (t : Ty) : Bool :=
  tyBeq (encTy C.names t) t && noBag C.names t && paramTyOk C.sig t && keyOkC C t &&
    PlainTy.plainTy R0.sorts (PlainTy.plainSorts R0.ctors R0.sorts) (fun _ => true) t &&
    foTy R0.sorts (foSorts R0.ctors R0.sorts) t && foKeys R0.ctors R0.sorts t &&
    ValueCount.sortsInhabitedB R0.sorts R0.ctors

/-- The types of keys and values of merges, other than primitive types and type parameters, that the encoded
input takes: any where its oracle admits every function, and those of `mergeWide` otherwise. -/
def mergeWideOf (C : Coverage) (R0 : InputRead) (t : Ty) : Bool :=
  (exactFns C).isEmpty || mergeWide C R0 t

/-- What the merges at keys or values of a type of `mergeKeyTy (mergeWide C R0)` ask of the type. -/
structure MergeFit (O : Oracle) (C : Coverage) (R0 : InputRead) (t : Ty) : Prop where
  enc : encTy C.names t = t
  noBag : noBag C.names t = true
  param : paramTyOk C.sig t = true
  keyOk : keyOkK (K0 C) C.sig.arity C.sig.paramKind (fun _ => true) t = true
  erase : erase t = t
  subst : subst_type [] t = t
  key : ∃ ok D E, KeyEq O R0.program R0.ctors R0.sorts t ok D E
  val : ∃ ok, ValEq O R0.program t ok

theorem mergeFit_of (hO : O.Sound) {C : Coverage} {R0 : InputRead} {cs : List Constructor}
    {ss : List ADTSort} {t : Ty} (h : mergeKeyTy (mergeWide C R0) cs ss t = true) :
    MergeFit O C R0 t := by
  simp only [mergeKeyTy, Bool.or_eq_true, Bool.and_eq_true] at h
  rcases h with h | ⟨⟨⟨⟨h, -⟩, -⟩, -⟩, -⟩
  · exact ⟨encTy_key h, noBag_key h, paramTyOk_key h, keyOkK_key h, erase_key h, subst_type_key h,
      ⟨_, _, _, keyEq_key hO h⟩, ⟨_, valEq_key hO h⟩⟩
  · simp only [mergeWide, Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨he, hn⟩, hp⟩, hk⟩, hpl⟩, hfo⟩, hfk⟩, hS⟩ := h
    exact ⟨tyBeq_eq _ _ he, hn, hp, keyOkC_sound hk, PlainTy.erase_plain hpl, subst_plain hpl,
      ⟨_, _, _, keyEq_plain hO (fs := R0.funs) (is := R0.interps) hpl hfo (FoKeys.of_foKeys hfk)
        (ValueCount.sortsInhabitedB_sound hS)⟩,
      ⟨_, valEq_plain hO (fs := R0.funs) (is := R0.interps) hpl hfo (FoKeys.of_foKeys hfk)⟩⟩

/-- Values of the types of keys and values of merges hold no functions. -/
theorem merge_not_held {Q : Program} {wide : Ty → Bool} {T : Ty} (h : mergeKeyTy wide (pCs Q) (pSs Q) T = true)
    {ts : List Ty} {u : Ty} : ¬Held Q (.FunctionType ts u) T := by
  simp only [mergeKeyTy, Bool.or_eq_true, Bool.and_eq_true] at h
  rcases h with h | ⟨⟨⟨-, h⟩, -⟩, -⟩
  · intro hh
    cases T <;> simp only [MergeTyped.keyTy, Bool.false_eq_true] at h <;> cases hh
  · exact not_held_fo h

/-- The types of `exactSet` hold no datatype of the encoder, and their kinds are those of `kindOf`: those of
`exactFns C` by `fnsCheck` and `fnsForwardCheck`, those of `pastFns` by definition. -/
theorem exactSet_kind (hok : C.Ok) (hfc : fnsForwardCheck C = true) {T : Ty} {k : Kind}
    (hm0 : (T, k) ∈ exactSet C R0) : noBag C.names T = true ∧ kindOf (K_of C) T = k := by
  rcases hm0 with hm0 | ⟨-, -, -, hnb, hk⟩
  · have hm := exactFns_sub _ hm0
    have hG := hok.2.2.2.2.2
    simp only [Inox.Input.fnsCheck, Bool.and_eq_true, List.all_eq_true] at hG
    refine ⟨(hG _ hm).1.1, ?_⟩
    have hki := List.all_eq_true.1 (Bool.and_eq_true_iff.1 hfc).1 _ hm
    simp only [Bool.and_eq_true, fnKindIn] at hki
    obtain ⟨-, hki⟩ := hki
    split at hki
    · rename_i k' hk'
      rw [← kindEq_eq hki]
      exact pkind_kind C _ _ hk'
    · cases hki
  · exact ⟨hnb, hk.symm⟩

open Classical in
/-- The oracle of the encoded input admits the merges of maps, which are functions of the input that
encode to themselves. -/
theorem mergeAdm_encoded (hO : O.Sound) (hTA : O.Answered) (hTW0 : O.AdmitsAll R0.program)
    (hTWF : O.AdmitsAll Re.program)
    (hok : C.Ok) (hel : elemsOk C.plain = true) (hfit : FitAll C R0)
    (hfc : fnsForwardCheck C = true) {Ls : List LambdaEntry}
    {K V : Ty} (hK : MergeFit O C R0 K) (hV : MergeFit O C R0 V)
    (hKh : ∀ ts u, ¬Held Re.program (.FunctionType ts u) K) (hVh : ∀ ts u, ¬Held Re.program (.FunctionType ts u) V) :
    MergeAdm (varOracle O C R0 Re Ls) Re.program K V := by
  intro m a b hma hmb hab
  show encAdmits O R0.program Re.program C.names (relAt O C R0 Re) (fun _ => veq O R0.program) (elemsAt C)
    (sigOf C) (exactSet C R0) Re.program _ _ = true
  unfold encAdmits
  split
  · next h =>
    obtain ⟨-, T, k, hm0, e⟩ := h
    obtain ⟨hnbT, hk⟩ := exactSet_kind hok hfc hm0
    have hee : encTy C.names (mergeFnTy K V) = mergeFnTy K V := by
      simp [mergeFnTy, encTy, encTys, hK.enc, hV.enc]
    have hnb : noBag C.names (mergeFnTy K V) = true := by
      simp [mergeFnTy, noBag, noBags, hK.noBag, hV.noBag]
    have hT : T = mergeFnTy K V := encTy_inj (N := C.names) hnbT hnb (by rw [hee, e])
    subst hT
    obtain ⟨_, _, _, hK'⟩ := hK.key
    obtain ⟨_, hV'⟩ := hV.val
    have hty : O.has_type R0.program (.Env [] []) (.ClosureV (mergeParams K V m a b) (mergeBody m a b) (.Env [] []))
        (mergeFnTy K V) = true :=
      hO.det (det_has_type_mergeFn hO hK' hV' hma hmb hab fun _ _ _ _ _ _ => hTW0 _ _)
    have had := FnTyping.typed_admitted hO hTA hty
    rw [env_types, Inox.Bridge.resolve_empty hO] at had
    refine decide_eq_true ⟨_, k, _, hm0, e, had, .of_typed (by simp only [erase, erase_all, hK.erase, hV.erase]) hty, ?_⟩
    have hgt : instances_ok R0.program [] [] = true := by simp [instances_ok]
    obtain ⟨Te, hTe, -, harg⟩ := closureFit_nil_of hel (hfit _ hgt) hO
    have hkp : kindsOf (K_of C) (erase_all (subst_types (env_subst O [])
        (param_types (mergeParams K V m a b)))) =
        [.set (kindOf (K_of C) K), .map (kindOf (K_of C) K) (kindOf (K_of C) V),
          .map (kindOf (K_of C) K) (kindOf (K_of C) V)] := by
      simp [mergeParams, param_types, env_subst, subst_types, subst_type, hK.subst,
        hV.subst, erase_all, erase, hK.erase, hV.erase, kindsOf, Encoded.kindOf]
    have harg := harg (mergeParams K V m a b) (by
      simp [mergeParams, param_types, paramTyOk, keyOkK, K_of, hK.param, hV.param, hK.keyOk, hV.keyOk])
    rw [hkp] at harg
    rw [← hk]
    exact (rel_mergeFn hTe hK.enc hV.enc hK.noBag hV.noBag hma hmb hab rfl harg).toE
  · next hG0 =>
    split
    · next h =>
      obtain ⟨-, ts, u, k, hm, hh⟩ := h
      cases hh with
      | fn e => exact absurd ⟨rfl, _, _, hm, e.symm⟩ hG0
      | res hh =>
        cases hh with
        | key hh => exact absurd hh (hKh _ _)
        | val hh => exact absurd hh (hVh _ _)
    · rw [tagAdmits_eq (by simp [mergeFnTy])]; exact hTWF _ _

end

end Inox.BagInput
