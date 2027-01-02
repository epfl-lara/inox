/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.AdmissibleIff
public import Inox.Joined.ChainCodes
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
# Evaluation keeps the values that the semantics admits

`KeepsAdmitted O P` holds of an oracle that admits each closure that type checks, as one that admits every
closure does (`Oracle.AdmitsChecked`).
-/

namespace Inox.Joined

open Inox.Semantics Inox.Bridge

/-- The oracle admits the closures that type check at `P`. -/
def _root_.Inox.Semantics.Oracle.AdmitsChecked (O : Oracle) (P : Program) : Prop :=
  ∀ T v, admissible O P (O.lambdas P) T v = true → O.admits P (erase T) v = true

/-- An oracle that admits every closure admits those that type check. -/
theorem _root_.Inox.Semantics.Oracle.AdmitsAll.checked {O : Oracle} {P : Program}
    (h : O.AdmitsAll P) : O.AdmitsChecked P := fun T v _ => h (erase T) v

/-- Such an oracle admits, as the semantics does, those that type check. -/
theorem admitted_of_checked {O : Oracle} {P : Program} (hCh : O.AdmitsChecked P) (T : Ty)
    (ps : List Param) (b : Expr) (e : Env)
    (h : admissible O P (O.lambdas P) T (.ClosureV ps b e) = true) :
    admitted O P T (.ClosureV ps b e) = true := by
  unfold admitted
  simp [h, hCh _ _ h]

/-- `admitted_of_checked`, as `AdmitsChecked`. -/
theorem _root_.Inox.Semantics.Oracle.AdmitsChecked.joined {O : Oracle} {P : Program}
    (hCh : O.AdmitsChecked P) : AdmitsChecked O P :=
  admitted_of_checked hCh

section
variable {O : Oracle} {P : Program}

/-- Admissibility doesn't hold of every value: bags have positive counts. -/
theorem admissible_not_all : ¬∀ T v, Ask.admissible O P T v := fun h => by
  have := (h (.BagType .IntegerType) (.BagV .IntegerType [.BagEntry (.IntV 0) 0])).2.1 _ _ (.head _)
  omega

theorem tcva_admissible_of_admitted {T : Ty} {v : Value} (h : TCV O P T v) :
    TCVA (.admissible O P) P T v :=
  tcva_mono (AsksAdmissible.out (A := .admitted O P)) h

open Classical in
/-- Only closures are admissible at a type of functions. -/
theorem not_asksNoClo_admissible : ¬AsksNoClo (.admissible O P) := fun h => by
  have h : Inox.Semantics.admissible _ _ _ _ _ = true := h
  unfold Inox.Semantics.admissible at h
  obtain ⟨w, gt, hg⟩ := of_decide_eq_true h
  simp only [Bool.and_eq_true] at hg
  obtain ⟨hev, -, hk⟩ := hg
  cases (Inox.Equivalent.eqv_iff _ _).1 hev
  simp [erase, value_checks] at hk

/-- The closures that evaluation makes are admitted or opaque where they are admissible, if the oracle
admits each admissible closure or marks it opaque. -/
theorem lamsOk_admitted_of (hA : AdmitsOrOpaque O P) {GT : List (Callee × List Ty × List Ty × Ty)}
    {σ Γ : List (Id × Ty)} {e : Expr} (h : LamsOk (.admissible O P) P GT σ Γ e) :
    LamsOk (.admitted O P) P GT σ Γ e :=
  ⟨fun Δ ps b hm U hb tys vs hag hTI hbd hv =>
    hA.cloAsk (CloAsk.admissible (h.lams Δ ps b hm U hb tys vs hag hTI hbd fun x T a hx ha =>
      tcva_admissible_of_admitted (hv x T a hx ha))),
    fun Δ p hp tys => (h.asms Δ p hp tys).imp fun h => absurd h not_asksNoClo_admissible⟩

/-- `lamsOk_admitted_of`, at a root. -/
theorem lamsAt_admitted_of (hA : AdmitsOrOpaque O P) {GT : List (Callee × List Ty × List Ty × Ty)}
    {σ Γ0 Γ : List (Id × Ty)} {tys : List TypeBinding} {vs0 : List Binding} {e : Expr}
    (h : LamsAt (.admissible O P) P GT σ Γ0 tys vs0 Γ e) : LamsAt (.admitted O P) P GT σ Γ0 tys vs0 Γ e :=
  ⟨fun Δ ps b hm U hb hag vs hbd hv hR =>
    hA.cloAsk (CloAsk.admissible (h.lams Δ ps b hm U hb hag vs hbd (fun x T a hx ha =>
      tcva_admissible_of_admitted (hv x T a hx ha)) hR)),
    fun Δ p hp => (h.asms Δ p hp).imp fun h => absurd h not_asksNoClo_admissible⟩

/-- Evaluation makes admitted closures where it makes admissible ones, if the oracle admits each
closure that type checks. -/
theorem evalAdmits_admitted_of (hA : AdmitsOrOpaque O P) (h : EvalAdmits (.admissible O P) P) :
    EvalAdmits (.admitted O P) P where
  apply hGT hb hbd hv hag hA' := lamsAt_admitted_of hA (h.apply hGT hb hbd
    (fun x T a hx ha => tcva_admissible_of_admitted (hv x T a hx ha)) hag
    hA'.toAdmissible)
  call hGT q hq g hg _ _ _ _ _ _ hf := lamsOk_admitted_of hA (h.call hGT q hq g hg _ _ _ _ _ _ hf)
  interp hGT q hq f hf _ _ _ _ _ _ hl := lamsOk_admitted_of hA (h.interp hGT q hq f hf _ _ _ _ _ _ hl)

end

/-- `KeepsAdmitted`, where lists of equivalent values are of distinct elements alike, admitted
closures are of type-checked closures, equivalent closures are admitted alike, the oracle admits
the closures of pure bodies that type check, the operations on collections keep their elements
distinct, and evaluation keeps the closures that the semantics admits. -/
theorem keepsAdmitted_of {O : Oracle} (hO : O.Sound) {P : Program} (hD : DistinctEv O P)
    (hAC : AdmitsCaptured (.admitted O P) O P) (hAe : AdmittedEv O P) (hOe : OpaqueEv O P)
    (hP : AdmitsPure O P)
    (hC : ∀ {O' : Oracle}, O'.SoundRest → CollsOk (.admitted O P) O' P)
    (hE : EvalAdmits (.admitted O P) P) (hAs : AsmsAlike O P) : KeepsAdmitted O P :=
  { hAC with
    distinct := hD
    pure := hP
    admits := hE
    ev := askEv_admitted hD hAe hOe
    colls := hC hO.toSoundRest
    collsWith := fun _ => hC (Oracle.soundRest_withAnswers hO.toSoundRest _)
    asms := hAs }

/-- `keepsAdmitted_of`, for an oracle that answers as determined, admits each admissible closure or
marks it opaque, and admits and marks equivalent closures alike. -/
theorem keepsAdmitted_of_checked {O : Oracle} (hO : O.Sound) {P : Program} (hTW : O.Answered)
    (hA : AdmitsOrOpaque O P) (hAe : AdmittedEv O P) (hOe : OpaqueEv O P)
    (hC : ∀ {O' : Oracle}, O'.SoundRest → CollsOk (.admitted O P) O' P)
    (hE : EvalAdmits (.admitted O P) P) (hAs : AsmsAlike O P) : KeepsAdmitted O P :=
  have hD : DistinctEv O P := distinctEv_of_respecting hO.toSoundRest hTW.respecting
  keepsAdmitted_of hO hD
    (admitsCaptured hO.toSoundRest (askChecked_admitted hD hAe hA) (askEv_admitted hD hAe hOe)) hAe hOe hA.pure
    hC hE hAs

end Inox.Joined
