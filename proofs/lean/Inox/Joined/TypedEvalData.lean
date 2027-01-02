/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.CheckedInv
public import Inox.Joined.DetParams
public import Inox.Joined.EqCov
public import Inox.Joined.FreeVars
public import Inox.Joined.LamHasType
public import Inox.Joined.LamsPure
public import Inox.Joined.LamResults
import all Inox.Semantics

@[expose] public section

/-!
# Evaluation gives data that Inox types

Evaluation builds the data of a sort with an invariant only where the latter holds of it, in the bodies of the
functions that it calls too. So an expression whose variables have values that Inox types, of types without
function values, has only values of its type as Inox types it, whatever it calls (`evalData_typed`).
-/

namespace Inox.Joined

open Inox.Semantics Inox.Bridge

/-- The program is such that evaluation keeps the invariants of data (`eval_checked`): the invariants read no answers,
give Booleans and have no type parameters, and the fields of its data are of `HasTyOk`. -/
def evalInvs (fs : List FunDef) (cs : List Constructor) (ss : List ADTSort) : Bool :=
  qaFnsOk fs ss (qaFns fs) && hasTyFieldsB (.Program fs cs ss [] .ExtensionalEquality .TotalFunctions) &&
    ss.all fun
      | .Sort _ _ (some i) _ => match lookup_fun fs i with
        | .Ok (.FunDef _ tps _ _ _ _) => tps.isEmpty
        | _ => true
      | _ => true

/-- A type without function values, whose values satisfy their invariants where Inox types them. -/
def invDataTy (fs : List FunDef) (cs : List Constructor) (ss : List ADTSort) (T : Ty) : Bool :=
  detParamTy (.Program fs cs ss [] .ExtensionalEquality .TotalFunctions) T && HasTyOk ss T && eqCovFs fs cs ss T

/-- A type without function values that data of types without refinements is of: Inox gives it to the values of it that
satisfy their invariants. -/
def dataRes (cs : List Constructor) (ss : List ADTSort) (U : Ty) : Bool :=
  match rankTypes cs ss (fun _ => false) 2000 8 U with
  | some L => L.all fun
    | (_, .typed, .FunctionType _ _) => false
    | (_, .typed, .ADTType s _) => cs.all fun | .Constructor _ s' fs => s' != s || Inox.Quotient.simpleA (param_types fs)
    | _ => true
  | none => false

/-- The free variables of `e`, of their types in `Γ`, if these are of `invDataTy` and Inox types their values: those of `D`,
and those of `totalTy`. -/
def invDataCtx (fs : List FunDef) (cs : List Constructor) (ss : List ADTSort) (Γ D : List (Id × Ty)) :
    List Id → Option (List (Id × Ty))
  | [] => some []
  | x :: xs => match ibVarTy Γ x, invDataCtx fs cs ss Γ D xs with
    | some T, some Δ => if (totalTy cs ss T || (D.lookup x).any (tyBeq · T)) && invDataTy fs cs ss T then some ((x, T) :: Δ) else none
    | _, _ => none

/-- The values of `e` are of its type `U` as Inox types them, as the values of its variables are (`invDataCtx`). -/
def evalData (fs : List FunDef) (cs : List Constructor) (ss : List ADTSort) (GT : List (Callee × List Ty × List Ty × Ty))
    (σ Γ D : List (Id × Ty)) (e : Expr) (U : Ty) : Bool :=
  !isFnTy U && dataRes cs ss U && match invDataCtx fs cs ss Γ D (fvE e) with
  | some Δ => lamsPure cs ss GT σ Δ e && (tcE cs ss GT σ Δ e).any (tyBeq · U) && evalInvs fs cs ss
  | none => false

section
variable {O : Oracle} {P : Program}

theorem evalInvs_ok (hO : O.Sound) (h : evalInvs (pFs P) (pCs P) (pSs P) = true) :
    Inox.QaFree.QaProg ((qaFns (pFs P)).contains ·) P ∧ AllInvsBool O P ∧ HasTyFields P ∧ InvStable O P := by
  obtain ⟨fs, cs, ss, is, eqs, ft⟩ := P
  simp only [evalInvs, pFs, pCs, pSs, Bool.and_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have hB : allInvsBool fs ss = true := by
    simp only [qaFnsOk, Bool.and_eq_true] at h1; exact h1.2
  refine ⟨qaProg_of_qaFnsOk h1, allInvsBool_sound hO hB, hasTyFieldsB_ok h2, invStable_mono ?_⟩
  intro s k tparams f eqf hs g tps ids pts r b hf
  have := List.all_eq_true.mp h3 _ (Inox.QaFree.lookup_sort_mem hs)
  simp only [pFs] at hf
  simpa only [hf, List.isEmpty_iff] using this

/-- The variables of `invDataCtx` are the given ones, with values that satisfy their invariants. -/
theorem invDataCtx_ok [KeepsAdmitted O P] (hO : O.Sound) (hTW : O.TypingWF P) {F : Id → Bool} (hF : Inox.QaFree.QaProg F P)
    (hB : AllInvsBool O P) (hFs : HasTyFields P) {Γ D : List (Id × Ty)} {vs : List Binding} (hΓ : CtxV O P Γ vs)
    (hD : ∀ x T w, D.lookup x = some T → lookup_var vs x = .Ok w → TypedV O P T w) :
    ∀ {xs : List Id} {Δ : List (Id × Ty)}, invDataCtx (pFs P) (pCs P) (pSs P) Γ D xs = some Δ →
      CtxVA (.checked O P) P Δ vs ∧ ∀ x ∈ xs, ibVarTy Δ x = ibVarTy Γ x
  | [], Δ, h => by cases h; exact ⟨fun _ _ _ h => by simp [ibVarTy] at h, fun _ h => by cases h⟩
  | x :: xs, Δ, h => by
    rw [invDataCtx] at h
    split at h
    · next T Δ' hT hΔ =>
      split at h
      · next hc =>
        cases h
        obtain ⟨h1, h2⟩ := invDataCtx_ok hO hTW hF hB hFs hΓ hD hΔ
        simp only [invDataTy, detParamTy, Bool.and_eq_true, Bool.or_eq_true, Option.any_eq_true] at hc
        obtain ⟨hv, ⟨⟨hs, he⟩, hK⟩, hQ⟩ := hc
        have he := tyBeq_eq _ _ he
        refine ⟨fun y V a hy ha => ?_, fun y hy => ?_⟩
        · rw [ibVarTy] at hy
          split at hy
          · next hxy =>
            cases hy; subst hxy
            have ht : O.has_type P (.Env [] []) a T = true := by
              rcases hv with hv | ⟨V, hV, hv⟩
              · exact hTW.toAnswered.detC _ _ (typed_of_tcv hO hTW T (.inr hv) he [] (he ▸ hΓ _ _ _ hT ha))
              · obtain rfl := tyBeq_eq _ _ hv
                exact hTW.toAnswered.detC _ _ (hD _ _ _ hV ha [])
            have hQ : EqCov P T := eqCovB_ok (by
              rw [← eqCovB_program P [] .NoFunctionEquality .PartialFunctions]
              obtain ⟨_, _, _, _, _, _⟩ := P; exact hQ)
            have := checked_of_typed hO hTW.toAnswered hF hB (settledProg_detData hO hTW.toAnswered P) hFs (E := .Env [] [])
              .nil .nil hK (by obtain ⟨_, _, _, _, _, _⟩ := P; exact hs)
              (by rw [env_types, Inox.QEquiv.resolveT_nil, he]; exact hQ) ht
            rwa [env_types, Inox.QEquiv.resolveT_nil] at this
          · exact h1 y V a hy ha
        · rw [ibVarTy]
          split
          · next hxy => subst hxy; exact hT.symm
          · next hxy => exact h2 y ((List.mem_cons.mp hy).resolve_left hxy)
      · cases h
    · cases h

/-- Inox gives the values that satisfy their invariants the types of `dataRes`. -/
theorem dataRes_typed [KeepsAdmitted O P] (hO : O.Sound) (hTW : O.TypingWF P) {F : Id → Bool} (hF : Inox.QaFree.QaProg F P)
    (hI : InvStable O P) {U : Ty} (h : dataRes (pCs P) (pSs P) U = true) (hU : erase U = U) {v : Value}
    (hv : TCVA (.checked O P) P U v) : O.DetC QEquiv.SQ (.has_type P (.Env [] []) v U) true := by
  unfold dataRes at h
  split at h
  swap
  · cases h
  next L hr =>
  obtain ⟨hm, hL⟩ := rankTypes_ok hr
  have hno : ∀ {Ts V}, (8, .typed, .FunctionType Ts V) ∉ L := fun hm => by
    have := List.all_eq_true.mp h _ hm
    simp at this
  refine typed_of_tcva (A := .checked O P) (ok := fun T => (8, .typed, T) ∈ L) hO.toSoundRest hTW.toAnswered
    ((ranked_of_ok hL).parts 8) descends_true (fun T w hk hw _ ha => ?_) (fun _ _ _ hk => absurd hk hno) hv trivial hm hU
  by_cases hA : ∃ s tps, T = .ADTType s tps
  · obtain ⟨s, tps, rfl⟩ := hA
    cases w with
    | ADTV c t xs =>
      obtain ⟨_, _, _, e, hF', -⟩ := tcv_adt hw
      cases e
      refine adtAsk_of_invAt hO hTW.toAnswered hF hI (fun c' fs hc => ?_) (ha.2 s tps rfl)
      have := List.all_eq_true.mp (List.all_eq_true.mp h _ hk) _ (Inox.Simplified.lookup_ctor_mem hc).1
      simpa using this
    | _ => trivial
  · exact ask_typed_of_admitted (fun s tps e => absurd ⟨s, tps, e⟩ hA) (fun Ts V e => hno (e ▸ hk)) ha.1

/-- **Evaluation gives data that Inox types.** -/
theorem evalData_typed [KeepsAdmitted O P] (hO : O.Sound) (hTW : O.TypingWF P)
    {GT : List (Callee × List Ty × List Ty × Ty)} (hGT : GTSub P GT) {σ Γ D : List (Id × Ty)} (hag : TyAgree σ [])
    {vs : List Binding} (hΓ : CtxV O P Γ vs) {e : Expr} (hb : CtxBound Γ vs e)
    (hD : ∀ x T w, D.lookup x = some T → lookup_var vs x = .Ok w → TypedV O P T w) {U : Ty}
    (h : evalData (pFs P) (pCs P) (pSs P) GT σ Γ D e U = true) {m : Int} {r : Value}
    (hr : eval O P true m (.Env [] vs) e = .Ok r) : TypedV O P U r := by
  simp only [evalData, Bool.and_eq_true] at h
  obtain ⟨⟨-, hU⟩, h⟩ := h
  split at h
  swap
  · cases h
  next Δ hΔ =>
  simp only [Bool.and_eq_true, Option.any_eq_true] at h
  obtain ⟨⟨hL, T, hT, hTU⟩, hI⟩ := h
  obtain rfl := tyBeq_eq _ _ hTU
  obtain ⟨hF, hB, hFs, hI⟩ := evalInvs_ok hO hI
  obtain ⟨h1, h2⟩ := invDataCtx_ok hO hTW hF hB hFs hΓ hD hΔ
  have hE := tcE_erased' hT
  have hL' := KeepsAdmitted.lamsOk_sub hO hGT hL
  have := KeepsAdmitted.admits (O := O) (P := P)
  have : CollsOk (.checked O P) O P := withAnswers_self O ▸ collsOk_checked hO hF hB hTW.toAnswered.consistentC
  have hv := tcva_eval_sub hO.toSoundRest (evalOk_of_sound hO).call m hGT hT ((lamsOk_checked hL').root (.inr tysOk_nil))
    rooted_self h1 (fun x hx => by rw [h2 x (fvE_sound _ hx)]; exact hb x hx) hag r hr
  rw [hE] at hv
  exact fun E => hTW.toAnswered.detC_congr (sq_erased hE [] E _) (dataRes_typed hO hTW hF hI hU hE hv)

end

end Inox.Joined
