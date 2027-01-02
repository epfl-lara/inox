/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.BagInput.Functions
public import Inox.BagInput.ExactLams
public import Inox.BagInput.Opaque
public import Inox.BagInput.VarFns
public import Inox.Joined.KeepsOf
public import Inox.Joined.ProgLamsCheck
public import Inox.Joined.InterpLams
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
# Evaluation keeps closures admissible for the oracle of the encoded input

The hypotheses `InKeeps`, `VarKeeps` and `KeepsAdmitted` of `no_solution_of_checkVars`, for the
oracle `varOracle O C R0 Re Ls`, with `plain` the types that the semantics types by `TCV`
(`HasTyOk`):

* in the input, the oracle answers as `O`, so evaluation keeps closures admissible where `O`
  lists the lambdas of the input (`keeps_varOracle_in`);
* in the encoded input, evaluation keeps closures admissible where `Ls` lists the lambdas of the
  encoded input (`varKeeps_of_plain`), and the oracle admits every closure, or has it as opaque at the types of
  functions of `exactFns`, so evaluation keeps them admitted (`keepsAdmitted_varOracle`).

`varOracle_typing` says what the oracle admits where some types of functions are of `exactFns`.

What is left of `InKeeps` and `VarKeeps` is that the types of the coverage are of `HasTyOk`.
-/

namespace Inox.BagInput

open Inox.Semantics Inox.Bags Inox.Typing Inox.Encoded Inox.Input Inox.Joined

section
variable {O : Oracle} {C : Coverage} {R0 Re : InputRead} {Ls : List LambdaEntry}
variable (hO : O.Sound) (hTA : O.Answered) (hR : O.Respects) (hne : R0.program ≠ Re.program)
include hO hTA hR hne

theorem varOracle_sound : (varOracle O C R0 Re Ls).Sound := encOracle_sound hO hTA hR hne

omit hO hTA hR in
open Classical in
theorem varOracle_lambdas_in :
    (varOracle O C R0 Re Ls).lambdas R0.program = O.lambdas R0.program := by
  simp [varOracle, encOracle, Oracle.splice, Oracle.withAnswers, hne]

omit hO hTA hR in
/-- In the input, the oracle admits the closures that `O` does. -/
theorem varOracle_admits_in (t : Ty) (v : Value) :
    (varOracle O C R0 Re Ls).admits R0.program t v = O.admits R0.program t v := by
  show encAdmits O R0.program Re.program C.names (relAt O C R0 Re) (fun _ => veq O R0.program)
    (elemsAt C) (sigOf C) (exactSet C R0) R0.program t v = _
  simp [encAdmits, hne, tagAdmits_of_ne hne]

/-- **Evaluation keeps closures admissible in the input** for the oracle of the encoded input,
where `O` lists the lambdas of the input. -/
theorem keeps_varOracle_in {S : USig} (hLL : LamsListed O R0.program S)
    (hG : GenericWith R0.program S) (hcl : closedTC R0.program = true)
    (hW : InterpsWf R0.program) (hF : HasTyFields R0.program) :
    Keeps (varOracle O C R0 Re Ls) R0.program (fun t => HasTyOk (pSs R0.program) t = true ∧ EqCov R0.program (erase t)) :=
  keeps_lamsListed (varOracle_sound hO hTA hR hne) (encOracle_answered hO hTA hR hne)
    (fun ps b ctx => by rw [varOracle_lambdas_in hne]; exact hLL ps b ctx) hG hcl hW hF

/-- `InKeeps`, where the types of functions of the coverage are of `HasTyOk`. -/
theorem inKeeps_of_plain {S : USig}
    (hLL : LamsListed O R0.program S) (hG : GenericWith R0.program S) (hcl : closedTC R0.program = true)
    (hW : InterpsWf R0.program) (hF : HasTyFields R0.program)
    (hP : ∀ t k, FnsTyAt (sigOf C) C.names (TeOf C.elems) (OwnedBoth (varOracle O C R0 Re Ls) R0.program
      Re.program C.names (relAt (varOracle O C R0 Re Ls) C R0 Re) (elemsAt C) (sigOf C) (TeOf C.elems))
      (fun t k => (atTy (elemTy C.elems) C.elems t, k) ∈ exactFns C)
      (fun b s args k => (b, s, args, k) ∈ argSorts C) false t k → erase t = t →
      HasTyOk (pSs R0.program) t = true ∧ EqCov R0.program (erase t)) :
    InKeeps (varOracle O C R0 Re Ls) C R0 Re (fun t => HasTyOk (pSs R0.program) t = true ∧ EqCov R0.program (erase t)) :=
  ⟨keeps_varOracle_in hO hTA hR hne hLL hG hcl hW hF, hP⟩

omit hO hTA hR hne in
/-- **The oracle of the encoded input lists its lambdas** where `lamsListedB` accepts `Ls` for its functions and
the oracle lists next to these the interpretations that aren't pure (`nonPureEntries`), where the bodies of these
have no lambdas and type check. -/
theorem lamsListed_varOracle {S : USig}
    (hS : Re.SigAgree S) (hN : NonPureNoLam Re.program) (hNG : NonPureGeneric Re.program S)
    (hLs : lamsListedB Re Ls = true) :
    LamsListed (varOracle O C R0 Re (Ls ++ nonPureEntries Re.program)) Re.program S := by
  intro ps b ctx
  rw [show (varOracle O C R0 Re (Ls ++ nonPureEntries Re.program)).lambdas Re.program =
    Ls ++ nonPureEntries Re.program from encOracle_lambdas]
  exact lamsListed_of_check_noLam hS hN hNG hLs ps b ctx

/-- Evaluation makes admissible closures in the encoded input, where `lamsListedB` accepts `Ls`. -/
theorem evalAdmits_varOracle {S : USig}
    (hLL : LamsListed (varOracle O C R0 Re Ls) Re.program S) (hG : GenericWith Re.program S) (hcl : closedTC Re.program = true)
    (hW : InterpsWf Re.program) :
    EvalAdmits (.admissible (varOracle O C R0 Re Ls) Re.program) Re.program :=
  evalAdmits_lamsListed (varOracle_sound hO hTA hR hne).toSoundRest
    (distinctEv_of_respecting (varOracle_sound hO hTA hR hne).toSoundRest
      (encOracle_answered hO hTA hR hne).respecting) hLL hG hcl hW

omit hO hTA hR hne in
/-- The types at which `varOracle` admits only encodings are types of functions without refinements. -/
theorem exactSet_fns (hng : hasGenUnints R0 = false) (hG : exactFns C ≠ [] → exactFnsCheck C = true) {T : Ty}
    {k : Kind} (h : (T, k) ∈ exactSet C R0) : (∃ ts u, T = .FunctionType ts u) ∧ erase T = T := by
  have hm := exactFns_of_exactSet hng h
  have hG := hG fun e => by rw [e] at hm; cases hm
  simp only [exactFnsCheck, Bool.and_eq_true, List.all_eq_true] at hG
  obtain ⟨⟨he, -⟩, hf⟩ := hG.2 _ hm
  refine ⟨?_, tyEq_eq he⟩
  split at hf
  · next heq => cases heq; exact ⟨_, _, rfl⟩
  · cases hf

omit hO hTA hR hne in
/-- Closures of the types at which `varOracle` admits only encodings are opaque in the encoded program. -/
theorem varOracle_opaque (hng : hasGenUnints R0 = false) (hG : exactFns C ≠ [] → exactFnsCheck C = true)
    {ts : List Ty} {u : Ty} {k : Kind} (hm : (.FunctionType ts u, k) ∈ exactSet C R0)
    (he : erase (.FunctionType ts u) = .FunctionType ts u) (f : Value) :
    (varOracle O C R0 Re Ls).Opaque Re.program (encTys C.names ts) (encTy C.names u) f := by
  have h1 := erase_enc C.names (.FunctionType ts u)
  rw [he] at h1
  rw [encTy] at h1
  exact encOracle_opaque (Ps := R0.program) (P := Re.program) (N := C.names) (R := relAt O C R0 Re)
    (E := fun _ => veq O R0.program) (T0 := elemsAt C) (S := sigOf C) (G := exactSet C R0) (L := Ls)
    (fun _ _ h => (exactSet_fns hng hG h).1) (.inl ⟨_, k, hm, h1⟩) f

/-- **What the oracle of the encoded input admits**, where `O` admits every function: all functions where no type of
functions is of `exactFns`, and otherwise it has opaque closures in the encoded program, whose functions have to be
total. -/
theorem varOracle_typing (hng : hasGenUnints R0 = false) (hG : exactFns C ≠ [] → exactFnsCheck C = true)
    (hT : exactFns C ≠ [] → progPartial Re.program = false) (hAA : ∀ Q, O.AdmitsAll Q) (Q : Program) :
    (varOracle O C R0 Re Ls).TypingWF Q := by
  by_cases hx : exactFns C = []
  · exact (varOracle_typingWF hO hTA hR hne hng hx (hAA Q)).toTypingWF
  by_cases hq : Q = Re.program
  · have hno : ¬ (varOracle O C R0 Re Ls).NoOpaque Re.program := fun h => by
      obtain ⟨⟨T, k⟩, hm⟩ := List.exists_mem_of_ne_nil _ hx
      have hm := exactSet_of_exactFns (R0 := R0) hm
      obtain ⟨⟨ts, u, rfl⟩, he⟩ := exactSet_fns hng hG hm
      exact h _ _ _ (varOracle_opaque hng hG hm he .UnitV)
    exact { encOracle_answered hO hTA hR hne with
      admits_iff := fun h => absurd (hq ▸ h) hno
      noOpaque_partial := fun h => by rw [hq, hT hx] at h; cases h }
  · refine (Oracle.AdmitsAll.typingFull (fun t v => ?_) (encOracle_answered hO hTA hR hne)).toTypingWF
    show encAdmits O R0.program Re.program C.names (relAt O C R0 Re) (fun _ => veq O R0.program)
      (elemsAt C) (sigOf C) (exactSet C R0) Q t v = true
    rw [encAdmits, ite_eq_right fun h => hq h.1, ite_eq_right fun h => hq h.1, tagAdmits_of_ne hq]
    exact hAA Q t v

/-- **`KeepsAdmitted` for the oracle of the encoded input**, where `O` admits every closure and the oracle lists
the lambdas of the encoded input. -/
theorem keepsAdmitted_varOracle {S : USig} (hng : hasGenUnints R0 = false)
    (hGx : exactFns C ≠ [] → exactFnsCheck C = true) (hAA : O.AdmitsAll Re.program)
    (hLL : LamsListed (varOracle O C R0 Re Ls) Re.program S) (hG : GenericWith Re.program S) (hcl : closedTC Re.program = true)
    (hW : InterpsWf Re.program) (hAs : AsmsAlike (varOracle O C R0 Re Ls) Re.program) :
    KeepsAdmitted (varOracle O C R0 Re Ls) Re.program :=
  have hRsp : (varOracle O C R0 Re Ls).Respects := encOracle_respects hO hTA hR hne
  have hop : AdmitsOrOpaque (varOracle O C R0 Re Ls) Re.program := by
    intro _ _ _ _ _ h
    exact encOracle_opaqueOr (Ps := R0.program) (P := Re.program) (N := C.names) (R := relAt O C R0 Re)
      (E := fun _ => veq O R0.program) (T0 := elemsAt C) (S := sigOf C) (G := exactSet C R0) (L := Ls)
      (fun _ _ h => (exactSet_fns hng hGx h).1) hAA h
  keepsAdmitted_lamsListed (varOracle_sound hO hTA hR hne) (encOracle_answered hO hTA hR hne)
    hop
    (hRsp.admittedEv _) (hRsp.opaqueEv _) hLL hG hcl hW hAs


/-- `VarKeeps`, where `Ls` has the lambdas of the encoded input, and the encodings of the types of
the coverage are of `HasTyOk`. -/
theorem varKeeps_of_plain {S : USig}
    (hLL : LamsListed (varOracle O C R0 Re Ls) Re.program S) (hG : GenericWith Re.program S) (hcl : closedTC Re.program = true)
    (hW : InterpsWf Re.program) (hF : HasTyFields Re.program)
    (hA : ∀ Te tys tys', TysAt (varOracle O C R0 Re Ls) C.names (sigOf C).quant (TeOf Te) (elemsAt C)
      tys tys' → ∀ t k,
      FnsTyAt (sigOf C) C.names (TeOf Te) (PartsC (varOracle O C R0 Re Ls) R0.program Re.program C.names (relAt (varOracle O C R0 Re Ls) C R0 Re) (elemsAt C)
        (sigOf C) (TeOf Te))
        (fun t k => (atTy (elemTy C.elems) Te t, k) ∈ exactFns C)
        (fun b s args k => (b, s, args, k) ∈ argSorts C) false t k → erase t = t →
      HasTyOk (pSs Re.program) (encTy C.names ((varOracle O C R0 Re Ls).resolve tys t)) = true ∧
        EqCov Re.program (erase (encTy C.names ((varOracle O C R0 Re Ls).resolve tys t))))
    (hP : ∀ Te tys tys', TysAt (varOracle O C R0 Re Ls) C.names (sigOf C).quant (TeOf Te) (elemsAt C)
      tys tys' → ∀ t k,
      PosTy (sigOf C) C.names (TeOf Te) (PartsC (varOracle O C R0 Re Ls) R0.program Re.program C.names (relAt (varOracle O C R0 Re Ls) C R0 Re) (elemsAt C)
        (sigOf C) (TeOf Te)) (fun _ => True)
        (fun t k => (atTy (elemTy C.elems) Te t, k) ∈ exactFns C)
        (fun b s args k => (b, s, args, k) ∈ argSorts C)
        (fun t k => (atTy (elemTy C.elems) Te t, k) ∈ C.fnKinds)
        (fun s args k => (s, args, k) ∈ C.fnSorts) t k → erase t = t →
      HasTyOk (pSs Re.program) (encTy C.names ((varOracle O C R0 Re Ls).resolve tys t)) = true ∧
        EqCov Re.program (erase (encTy C.names ((varOracle O C R0 Re Ls).resolve tys t)))) :
    VarKeeps (varOracle O C R0 Re Ls) C R0 Re (fun t => HasTyOk (pSs Re.program) t = true ∧ EqCov Re.program (erase t)) :=
  have := evalAdmits_varOracle (C := C) (Ls := Ls) hO hTA hR hne hLL hG hcl hW
  ⟨keeps_of_admissible (varOracle_sound hO hTA hR hne) (encOracle_answered hO hTA hR hne)
    (distinctEv_of_respecting (varOracle_sound hO hTA hR hne).toSoundRest
      (encOracle_answered hO hTA hR hne).respecting) hF, hA, hP⟩

end

/-! ## Types closed under the unfolding of the semantics

The same, with `plain` any predicate closed under the unfolding of the semantics (`TyClosed`),
such as `tyOkS`, which allows datatypes with an equality of their own, as the bags of the encoder. -/

section
variable {O : Oracle} {C : Coverage} {R0 Re : InputRead} {Ls : List LambdaEntry}
variable (hO : O.Sound) (hTA : O.Answered) (hR : O.Respects) (hne : R0.program ≠ Re.program)
include hO hTA hR hne

/-- `keeps_varOracle_in` for a predicate closed under the unfolding of the semantics. -/
theorem keeps_varOracle_in_cl {S : USig} {Q : Ty → Prop}
    (hLL : LamsListed O R0.program S) (hG : GenericWith R0.program S)
    (hcl : closedTC R0.program = true) (hW : InterpsWf R0.program) (hQ : TyClosed R0.program Q) :
    Keeps (varOracle O C R0 Re Ls) R0.program Q :=
  have hV := varOracle_sound (C := C) (Ls := Ls) hO hTA hR hne
  have hTA' := encOracle_answered (P := Re.program) (N := C.names) (R := relAt O C R0 Re)
    (E := fun _ => veq O R0.program) (T0 := elemsAt C) (S := sigOf C) (G := exactSet C R0) (L := Ls) hO hTA hR hne
  have hD : DistinctEv (varOracle O C R0 Re Ls) R0.program :=
    distinctEv_of_respecting hV.toSoundRest hTA'.respecting
  have := evalAdmits_lamsListed hV.toSoundRest hD
    (fun ps b ctx => by rw [varOracle_lambdas_in hne]; exact hLL ps b ctx) hG hcl hW
  keeps_of_admissible_cl hV hTA' hD hQ

/-- `evalAdmits_varOracle` gives `Keeps` for a predicate closed under the unfolding of the
semantics. -/
theorem keeps_varOracle_cl {S : USig} {Q : Ty → Prop}
    (hLL : LamsListed (varOracle O C R0 Re Ls) Re.program S) (hG : GenericWith Re.program S)
    (hcl : closedTC Re.program = true) (hW : InterpsWf Re.program) (hQ : TyClosed Re.program Q) :
    Keeps (varOracle O C R0 Re Ls) Re.program Q :=
  have := evalAdmits_varOracle (C := C) (Ls := Ls) hO hTA hR hne hLL hG hcl hW
  keeps_of_admissible_cl (varOracle_sound hO hTA hR hne) (encOracle_answered hO hTA hR hne)
    (distinctEv_of_respecting (varOracle_sound hO hTA hR hne).toSoundRest
      (encOracle_answered hO hTA hR hne).respecting) hQ

end

end Inox.BagInput
