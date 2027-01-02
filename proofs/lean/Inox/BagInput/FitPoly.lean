/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.BagInput.UnintCalls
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
# `Fit` with functions with type parameters

`funFits` takes only functions without type parameters. `fitCheckP` also
takes functions with type parameters of the coverage (`funFitsP`): those whose body checks with
`polyOk`, whose element types don't mention their type parameters (`polyPlain`), and whose
parameters and result have the kinds of the generic entry of the coverage. Their calls are in
`sigOf C` at any type arguments (`polyAt`), so `fit_of_poly` gives `Fit` for any well typed list of
instances.
-/

namespace Inox.BagInput

open Inox.Semantics Inox.Bags Inox.Encoded Inox.Input Inox.Joined

variable {C : Coverage} {R0 : InputRead}

theorem freeTPs_append : ∀ ts us : List Ty, freeTPs (append_types ts us) = (freeTPs ts || freeTPs us)
  | [], _ => by simp [append_types, freeTPs]
  | t :: ts, us => by simp only [append_types, freeTPs, freeTPs_append ts us, Bool.or_assoc]

mutual
theorem freeTP_erase : ∀ t : Ty, freeTP (erase t) = freeTP t
  | .IntegerType | .BooleanType | .UnitType | .CharType | .RealType | .StringType | .BVType _ _
  | .FPType _ _ | .RoundingModeType | .PropType | .TypeParameter _ => rfl
  | .TupleType ts => by simp only [erase, freeTP, freeTPs_erase ts]
  | .ADTType _ ts => by simp only [erase, freeTP, freeTPs_erase ts]
  | .SetType t => by simp only [erase, freeTP, freeTP_erase t]
  | .BagType t => by simp only [erase, freeTP, freeTP_erase t]
  | .RefinementType _ t _ => by simp only [erase, freeTP, freeTP_erase t]
  | .MapType k v => by simp only [erase, freeTP, freeTP_erase k, freeTP_erase v]
  | .FunctionType ts t => by simp only [erase, freeTP, freeTPs_erase ts, freeTP_erase t]
  | .PiType ps t => by simp only [erase, freeTP, freeTPP_erase ps, freeTP_erase t]
  | .SigmaType ps t => by
    simp only [erase, freeTP, freeTPs_append, freeTPP_erase ps, freeTPs, freeTP_erase t, Bool.or_false]
theorem freeTPs_erase : ∀ ts : List Ty, freeTPs (erase_all ts) = freeTPs ts
  | [] => rfl
  | t :: ts => by simp only [erase_all, freeTPs, freeTP_erase t, freeTPs_erase ts]
theorem freeTPP_erase : ∀ ps : List Param, freeTPs (erase_params ps) = freeTPP ps
  | [] => rfl
  | .Param _ t :: ps => by simp only [erase_params, freeTPs, freeTPP, freeTP_erase t, freeTPP_erase ps]
end

/-- A function of the program has no type parameters and fits as `funFits` asks, or it is a
function with type parameters of the coverage whose element types don't mention them, its entry
of the coverage at the elements of its type parameters is total and has the kinds of the types of
its parameters and result, and the bags of those types are of elements of the coverage. -/
def funFitsP (C : Coverage) (d : FunDef) : Bool :=
  funFits C d || match d with
  | .FunDef g tparams _ pts r _ =>
    polyOk C && polyOf C g == some tparams && polyPlain C g && polyTotal C g &&
      C.sig.funsAt.all (fun e => e.1 != g || atOk C e) && bagsInL C tparams pts && bagsIn C tparams r &&
      match tparamElems C g tparams with
      | some js => match C.sig.sig.funs g js, pkinds C [] pts, pkind C [] r with
        | some (ks, k), some ks', some k' => kindsEq ks ks' && kindEq k k'
        | _, _, _ => false
      | none => false

/-- Whether the definitions of the input `R0` are those of the signature of the coverage, with the kinds
that `K_of C` gives their types (`fit_of_poly`). -/
def fitCheckP (C : Coverage) (R0 : InputRead) : Bool :=
  fitBase C R0 && R0.funs.all (funFitsP C)

/-- **The calls of functions with type parameters**: the calls of the functions of `funFitsP` are in
`sigOf C`. -/
theorem fnFit_poly {g : Id}
    (hfun : ∀ tparams ids pts r body, lookup_fun R0.funs g = .Ok (.FunDef g tparams ids pts r body) →
      funFitsP C (.FunDef g tparams ids pts r body) = true) : FnFit C R0 g := by
  intro tparams ids pts r body hl tps itps hlen hkey
  have hfi' := hfun _ _ _ _ _ hl
  simp only [funFitsP, Bool.or_eq_true] at hfi'
  rcases hfi' with hfi' | hfi'
  · simp only [funFits, Bool.and_eq_true, List.isEmpty_iff] at hfi'
    obtain ⟨⟨htp, hta⟩, hfi'⟩ := hfi'
    subst htp
    split at hfi'
    · rename_i ks k ks' k' hfa hks hk
      simp only [Bool.and_eq_true] at hfi'
      cases kindsEq_eq hfi'.1
      cases kindEq_eq hfi'.2
      refine ⟨?_, ?_⟩
      · have h1 := pkinds_kind C _ _ hks
        have h2 := pkind_kind C _ _ hk
        rw [show zip_params [] itps = [] from rfl, subst_nils, subst_nil, kindsOf_erase, kindOf_erase]
        simp only [sigOf, hfa, Option.some_or, h1, h2]
      · simp only [sigOf, hta, Bool.true_or]
    · cases hfi'
  · simp only [Bool.and_eq_true, beq_iff_eq] at hfi'
    obtain ⟨⟨⟨⟨⟨⟨⟨hpo, hpf⟩, hpl⟩, hpt⟩, hfa⟩, hbp⟩, hbr⟩, hfi'⟩ := hfi'
    have hel := polyOk_elems hpo
    rcases polyOk_gen hel hpo hpf with hn | ⟨js, ks, k, c, ps, b, b', hP⟩
    · split at hfi'
      · rename_i js' _
        split at hfi'
        · rename_i ks k ks' k' hfs _ _
          rw [hn] at hfs; cases hfs
        · cases hfi'
      · cases hfi'
    · simp only [hP.elems, hP.funs] at hfi'
      split at hfi'
      · rename_i ks' k' hks hk
        simp only [Bool.and_eq_true] at hfi'
        simp only [Option.some.injEq, Prod.mk.injEq] at k'
        obtain ⟨rfl, rfl⟩ := k'
        have e1 := kindsEq_eq hfi'.1
        have e2 := kindEq_eq hfi'.2
        have hE : erase_all tps = erase_all itps := hkey.symm
        have hl' : (erase_all tps).length = tparams.length := by rw [hE, length_erase_all]; exact hlen
        have hpa : polyAt C g tps = some (ks.map (instSub C tparams itps).kind, (instSub C tparams itps).kind k) := by
          simp only [polyAt, argTysAt, hpo, hpl, Bool.true_or, Bool.or_true, Bool.and_self, ↓reduceIte, hE,
            polyEntry_eq hP hpf, length_erase_all, hlen, instSub_erase]
        have h0 : C.sig.sig.funs g [] = none := by
          cases h0 : C.sig.sig.funs g [] with
          | none => rfl
          | some x =>
            obtain ⟨hl0, -⟩ := hP.others [] x.1 x.2 h0
            exact absurd (List.length_eq_zero_iff.1 hl0.symm) (polyOf_some hpf).1
        have hna : (C.sig.sig.funsAt g tps).or (polyAt C g tps) = polyAt C g tps := by
          cases hna : C.sig.sig.funsAt g tps with
          | none => rfl
          | some x =>
            have := List.all_eq_true.1 hfa _ (entryOf_mem hna)
            simp only [bne_self_eq_false, Bool.false_or] at this
            rw [(atOk_sound hpo this).2.1]; rfl
        refine ⟨?_, ?_⟩
        · have h1 : kindsOf (K_of C) (subst_types (zip_params tparams itps) pts) =
              ks.map (instSub C tparams itps).kind := by
            rw [kindsOf_subst hel _ _ _ (bagsInL_sound hel _ _ hbp),
              pkinds_kind C _ _ hks, ← e1]
          have h2 : kindOf (K_of C) (subst_type (zip_params tparams itps) r) = (instSub C tparams itps).kind k := by
            rw [kindOf_subst hel _ _ _ (bagsIn_sound hel _ _ hbr),
              pkind_kind C _ _ hk, ← e2]
          show ((C.sig.sig.funs g []).or (C.sig.sig.funsAt g tps)).or (polyAt C g tps) = _
          rw [h0, Option.none_or, hna, hpa, h1, h2]
        · show (C.sig.sig.total g [] || C.sig.sig.totalAt g tps ||
            ((polyAt C g tps).isSome && polyTotal C g)) = true
          rw [hpa, hpt]; simp
      · cases hfi'

/-- `fnFit_poly` of every function of `funFitsP`. -/
theorem fnsFit_poly (hf : R0.funs.all (funFitsP C) = true) : FnsFit C R0 := fun _ =>
  fnFit_poly fun _ _ _ _ _ hl => List.all_eq_true.1 hf _ (lookup_fun_some hl).1

/-- **`Fit` with functions with type parameters.** -/
theorem fit_of_poly (hel : elemsOk C.plain = true) (hf : fitCheckP C R0 = true)
    {gt : List Inst} (hgt : instances_ok R0.program gt gt = true) (hU : UnintDeclGen C R0) :
    Fit C.names (sigOf C) (teOf C) (K_of C) R0.ctors R0.sorts gt [] := by
  simp only [fitCheckP, Bool.and_eq_true] at hf
  exact fit_of_with hel hf.1 ((fnsFit_poly hf.2).inv _) (callFit_of (fnsFit_poly hf.2) hgt) (ucallFit_of hel hU (instDecl_of_all hgt))

/-- `Fit` at every well typed list of instances of the input, without type bindings: what the
consumers of `fit_of_poly` take. -/
def FitAll (C : Coverage) (R0 : InputRead) : Prop :=
  ∀ gt, instances_ok R0.program gt gt = true →
    Fit C.names (sigOf C) (teOf C) (K_of C) R0.ctors R0.sorts gt []

/-- **`FitAll` with functions with type parameters.** -/
theorem fitAll_poly (hel : elemsOk C.plain = true) (hf : fitCheckP C R0 = true) (hU : UnintDeclGen C R0) :
    FitAll C R0 :=
  fun _ hgt => fit_of_poly hel hf hgt hU

theorem fitBase_of_P (hf : fitCheckP C R0 = true) : fitBase C R0 = true := by
  simp only [fitCheckP, Bool.and_eq_true] at hf; exact hf.1

end Inox.BagInput
