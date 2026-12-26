/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.CodedCheck
public import Inox.Joined.LamsBy
public import Inox.Joined.TcESubst
public import Inox.Joined.PerClass
public import Inox.BagInput.UnintTypes
import all Inox.Semantics

@[expose] public section

/-!
# The lambdas that the query may name by codes are closed

Where `InputRead.codedClosedB` holds, the lambdas that evaluation comes to in the bodies of these
lambdas and of the functions are of them too (`codedClosed_body`, `codedClosed_fn`), as `LamsClosedBy`
asks, and the results of applications of function values that hold closures of these lambdas only, on
arguments that do, hold such closures only (`deepBy_apply`).
-/

namespace Inox.Joined
open Inox.Semantics Inox.Lams

section
variable {R : InputRead}

theorem lamsCoded_of_lamIn {P : Program} {GT : List (Callee × List Ty × List Ty × Ty)}
    {σ Γ Δ : List (Id × Ty)} {e : Expr} {qs : List Param} {c : Expr} (h : R.lamsCoded e = true)
    (hm : LamIn P GT σ Γ e Δ qs c) : R.Coded qs c := by
  obtain ⟨ctx', hx⟩ := exprLams_of_lamIn (t := fun _ _ => none) hm []
  exact List.all_eq_true.mp h _ hx

/-- **The lambdas that evaluation comes to in the body of a lambda that the query may name by a code
are such lambdas too**, where `codedClosedB` holds. -/
theorem codedClosed_body (h : R.codedClosedB = true) {P : Program}
    {GT : List (Callee × List Ty × List Ty × Ty)} {σ Γ Δ : List (Id × Ty)} {ps qs : List Param}
    {b c : Expr} (hc : R.Coded ps b) (hm : LamIn P GT σ Γ b Δ qs c) : R.Coded qs c := by
  simp only [InputRead.codedClosedB, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨-, hl⟩, hd⟩ := h
  simp only [InputRead.Coded, InputRead.codes, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true] at hc
  rcases hc with ⟨q, hq, -, he⟩ | hc
  · rw [← Inox.Lowered.exprEq_eq _ _ _ he] at hm
    exact lamsCoded_of_lamIn (hl q hq) hm
  · unfold InputRead.codesDiv at hc
    split at hc
    · next x i y d hdv =>
      simp only [Bool.and_eq_true, List.any_eq_true, beq_iff_eq] at hc
      obtain ⟨-, q, hq, -, he⟩ := hc
      have hdl := hd q hq
      rw [Inox.Lowered.exprEq_eq _ _ _ he] at hdl
      obtain ⟨ctx', hx⟩ := exprLams_of_lamIn (t := fun _ _ => none) hm []
      have hx' : (qs, c, ctx') ∈ exprLams (fun _ _ => none) [] d := by
        unfold divOf? at hdv
        split at hdv <;> cases hdv <;> simpa [exprLams] using hx
      exact List.all_eq_true.mp hdl _ hx'
    · cases hc

/-- **The lambdas that evaluation comes to in the body of a function of the input are lambdas that the
query may name by codes**, where `codedClosedB` holds. -/
theorem codedClosed_fn (h : R.codedClosedB = true) {GT : List (Callee × List Ty × List Ty × Ty)}
    {σ Γ Δ : List (Id × Ty)} {g nm : Id} {tparams ids : List Id} {pts : List Ty} {r : Ty} {body : Expr}
    {qs : List Param} {c : Expr}
    (hf : lookup_fun (progFuns R.program) g = .Ok (.FunDef nm tparams ids pts r body))
    (hm : LamIn R.program GT σ Γ body Δ qs c) : R.Coded qs c := by
  simp only [InputRead.codedClosedB, Bool.and_eq_true, List.all_eq_true] at h
  exact lamsCoded_of_lamIn (h.1.1 _ (lookup_fun_mem' hf)) hm

mutual
/-- Values that hold no function value hold no closure. -/
theorem heldIn_foVal : ∀ {v u : Value}, HeldIn v u → FoVal v → FoVal u
  | _, _, .refl _, h => h
  | _, _, .tuple hx hu, h => heldIn_foVal hu (foVals_mem h hx)
  | _, _, .adt hx hu, h => heldIn_foVal hu (foVals_mem h hx)
  | _, _, .set hx hu, h => heldIn_foVal hu (foVals_mem h hx)
  | _, _, .bag .., h => h.elim
  | _, _, .mapKey hx hu, h => heldIn_foVal hu (foEnts_mem h.1 hx).1
  | _, _, .mapValue hx hu, h => heldIn_foVal hu (foEnts_mem h.1 hx).2
  | _, _, .mapDefault hu, h => heldIn_foVal hu h.2
  | _, _, .clo .., h => h.elim
  | _, _, .prop .., h => h.elim
theorem foVals_mem : ∀ {xs : List Value} {x : Value}, FoVals xs → x ∈ xs → FoVal x
  | _ :: _, _, h, .head _ => h.1
  | _ :: _, _, h, .tail _ hx => foVals_mem h.2 hx
theorem foEnts_mem : ∀ {es : List MapEntry} {k w : Value}, FoEnts es → MapEntry.MapEntry k w ∈ es →
    FoVal k ∧ FoVal w
  | .MapEntry _ _ :: _, _, _, h, .head _ => ⟨h.1, h.2.1⟩
  | .MapEntry _ _ :: _, _, _, h, .tail _ hx => foEnts_mem h.2.2 hx
end

/-- Values that hold no function value hold closures of lambdas of any predicate only. -/
theorem deepBy_of_foVal {C : List Param → Expr → Prop} {v : Value} (h : FoVal v) : DeepBy C v :=
  fun _ _ _ hu => (heldIn_foVal hu h).elim

/-- **The interpretations of the uninterpreted functions of the input give no closures**, where these
have results of first-order types (`InputRead.unintsFoB`). -/
theorem interp_deepBy {C : List Param → Expr → Prop} (hD : Inox.BagInput.InterpsDeclared R)
    (hu : R.unintsFoB = true) {f f' : Id} {tps us : List Ty} {ps : List Id} {pts : List Ty} {r U : Ty}
    {body : Expr} (hl : lookup_interpretation (pIs R.program) f tps = .Ok (.Interpretation f' us ps pts r body))
    (hU : erase U = erase r) {A : Ask} {v : Value} (hv : TCVA A R.program (erase U) v) : DeepBy C v := by
  obtain ⟨-, -, hm⟩ := lookup_interpretation_spec hl
  obtain ⟨tparams, T, hT, hlen, -, hr⟩ := hD _ _ _ _ _ _ hm
  have h := List.all_eq_true.mp hu _ hT
  simp only [Bool.and_eq_true, List.isEmpty_iff] at h
  obtain ⟨rfl, hfo⟩ := h
  rw [List.zip_nil_left, tyAt_nil] at hr
  refine deepBy_of_foVal (foVal_of_tcv hv ?_)
  show foTy (pSs R.program) (foSorts (pCs R.program) (pSs R.program)) (erase U) = true
  rw [hU, hr]
  exact hfo

/-- **Calls of the uninterpreted functions of the input give values of their types that hold closures of
lambdas of any predicate `C` only**, where these have results of first-order types (`InputRead.unintsFoB`):
the values are those that the semantics admits, which hold no closure. -/
theorem evalInterps_lamsBy {C : List Param → Expr → Prop} {O O' : Oracle} (hO : O.SoundRest)
    (hO' : O'.SoundRest) (hM : CallMono O' R.program) [EvalLams (.admitted O R.program) R.program]
    [EvalInterps (.admitted O R.program) O' R.program] [CollsOk (.admitted O R.program) O' R.program]
    (hD : Inox.BagInput.InterpsDeclared R) (hu : R.unintsFoB = true) :
    EvalInterps (.lamsBy C O R.program) O' R.program where
  interp {GT} hGT f tps Ts U hg n _ tps0 tenv xs hx htps r hr := by
    have h := EvalInterps.interp (A := .admitted O R.program) hGT hg
      (fun _ => tcva_eval_k hO' hM _ _ le_rfl) tps0 tenv (lamsByL_admitted hx) htps hr
    unfold findInterp findK at hg
    obtain ⟨q, hq, hqe⟩ := Option.map_eq_some_iff.mp hg
    have hmem := List.mem_of_find?_eq_some hq
    have hqp := List.find?_some hq
    simp only [Bool.and_eq_true, beq_iff_eq] at hqp
    obtain ⟨-, f', us, ps, pts, r0, body, hl, -, ⟨-, hU⟩, -⟩ := hGT.unint hmem hqp.1
    have hU : erase U = erase r0 := by rw [← hU, hqe]
    exact tcva_lamsBy hO h (interp_deepBy hD hu hl hU h)

/-- **The lambdas that the query may name by codes are closed under the lambdas of their bodies**, and the
functions have no others (`LamsClosedL`), where `codedClosedB` holds. -/
theorem lamsClosedL_coded (h : R.codedClosedB = true) : LamsClosedL R.Coded R.program where
  body hc hm := codedClosed_body h hc hm
  fn hf hm := codedClosed_fn h hf hm

/-- **The lambdas that the query may name by codes are closed** (`LamsClosedBy`), where
`codedClosedB` holds and the input has no uninterpreted functions, so that its interpretations are none. -/
theorem lamsClosedBy_coded (h : R.codedClosedB = true) (hD : Inox.BagInput.InterpsDeclared R)
    (hu : R.unintTys = []) : LamsClosedBy R.Coded R.program where
  body hc hm := codedClosed_body h hc hm
  fn hf hm := codedClosed_fn h hf hm
  interp hl _ := by
    obtain ⟨-, -, hm⟩ := lookup_interpretation_spec hl
    obtain ⟨_, _, hT, -⟩ := hD _ _ _ _ _ _ hm
    rw [hu] at hT
    cases hT

/-- **The results of applications of function values that hold coded closures only, on arguments
that do, hold coded closures only**, where evaluation keeps these (`EvalAdmits`). -/
theorem deepBy_apply {O : Oracle} [KeepsAdmitted O R.program]
    [EvalLams (.lamsBy R.Coded O R.program) R.program] [EvalInterps (.lamsBy R.Coded O R.program) O R.program]
    (hO : O.Sound) {Ts : List Ty} {U : Ty} {f : Value}
    (hf : TCV O R.program (.FunctionType Ts U) f) (hdf : DeepBy R.Coded f) {xs : List Value}
    (hx : TCVL O R.program Ts xs) (hdx : ∀ x ∈ xs, DeepBy R.Coded x) {n : Int} {r : Value}
    (hr : apply O R.program true n f xs = .Ok r) : DeepBy R.Coded r :=
  have : CollsOk (.lamsBy R.Coded O R.program) O R.program := collsOk_lamsBy KeepsAdmitted.colls
  deepBy_of_tcva (apply_tcv hO (tcva_lamsBy hO.toSoundRest hf hdf) (tcvla_lamsBy hO.toSoundRest hx hdx) hr)

end

end Inox.Joined
