/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.AdmissibleIff
public import Inox.Joined.AdmitsLams
public import Inox.Joined.GenericCheck
public import Inox.Joined.InstComplete
public import Inox.Joined.LamInstances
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
# Instances of uninterpreted functions

A checker doesn't have the interpretations of the uninterpreted functions of the input, which a model
gives. It reads the calls of these functions at the types that the input declares, as `lamGtU` does. In a
model whose interpretations are of the types of their functions (`InterpsOk`), the body of
each interpretation type checks with instances of the functions that it calls. These instances and those
of the checker make one list that `instances-ok` accepts (`instsOf_ok`), in which the functions that the
checker reads have the same types.
-/

namespace Inox.Joined

open Inox.Semantics

/-- The interpretations of the input are of the types that it declares for their functions: as values
(`InputRead.InterpsTyped`), and in the types that they name (`InputRead.SigsFit`). The oracle admits what the
input says that it admits (`InputRead.exact`, `InputRead.admLams`, `InputRead.constEntries`). -/
class InterpsOk (O : Oracle) (R : InputRead) : Prop where
  typed : R.InterpsTyped O
  fit : R.SigsFit
  noOpaque : R.exact = false → O.NoOpaque R.program
  lams : ¬ O.NoOpaque R.program → O.AdmitsLams R.program R.admLams
  consts : ¬ O.NoOpaque R.program → O.AdmitsLams R.program R.constEntries

/-- An instance of an uninterpreted function that a checker reads is of its first declaration, without
type parameters. -/
theorem unintInsts_mem {R : InputRead} {f : Id} {tps ts : List Ty} {u : Ty}
    (h : (Callee.UninterpretedFun f, tps, ts, u) ∈ unintInsts R.unintTys) : tps = [] ∧
      (R.declSig f).1 = [] ∧ ts = erase_all (R.declSig f).2.1 ∧ u = erase (R.declSig f).2.2 ∧
      ∃ T, (f, [], T) ∈ R.unintTys ∧ isArrow T = true ∧ erase T = .FunctionType ts u := by
  obtain ⟨⟨g, _, _⟩, -, he⟩ := List.mem_filterMap.mp h
  dsimp only at he
  split at he
  · next f' Ts U hf =>
    cases he
    obtain rfl : f' = f := by simpa using List.find?_some hf
    refine ⟨rfl, ?_, ?_, ?_, _, List.mem_of_find?_eq_some hf, rfl, by simp only [erase]⟩ <;>
      simp only [InputRead.declSig, hf]
  · next f' ps U hf =>
    cases he
    obtain rfl : f' = f := by simpa using List.find?_some hf
    refine ⟨rfl, ?_, ?_, ?_, _, List.mem_of_find?_eq_some hf, rfl, by
      simp only [erase, erase_params_types]⟩ <;> simp only [InputRead.declSig, hf]
  · cases he

theorem fit_of_types : ∀ (ps : List Param) {Ts : List Ty}, erase_all (param_types ps) = Ts →
    ids_fit_exactly (param_ids ps) Ts = true
  | [], _, h => by subst h; rfl
  | .Param _ _ :: ps, _, h => by
    subst h
    simp only [param_types, erase_all, param_ids, ids_fit_exactly]
    exact fit_of_types ps rfl

theorem erase_all_subst_none (Ts : List Ty) : erase_all (subst_types [] Ts) = erase_all Ts := by
  rw [subst_types_map]; exact esubsts_nil Ts

theorem append_params_nil : ∀ ps : List Param, append_params ps [] = ps
  | [] => rfl
  | _ :: ps => by simp only [append_params, append_params_nil ps]

theorem param_ids_types_len : ∀ ps : List Param, (param_ids ps).length = (param_types ps).length
  | [] => rfl
  | .Param _ _ :: ps => by simp [param_ids, param_types, param_ids_types_len ps]

/-- The body of a type-checked closure in the empty environment type checks where its parameters are of the
types of those of the closure, at the type of the result, with instances that `instances-ok` accepts. -/
theorem body_of_tcv {O : Oracle} (hO : O.Sound) {A : Ask} {P : Program} {T : Ty} {v : Value} (h : TCVA A P T v)
    {ps : List Param} {b : Expr} (hv : v = .ClosureV ps b (.Env [] [])) {Ts : List Ty} {U : Ty}
    (hT : T = .FunctionType Ts U) :
    erase_all (param_types ps) = Ts ∧ ∃ gt, instances_ok P gt gt = true ∧
      type_of P gt [] (zip_params (param_ids ps) Ts) b = some U := by
  cases h <;> try first | (cases hv; done) | (cases hT; done)
  case base h => subst hv hT; simp [baseV] at h
  case clo GT hGT σ Γ U' hb hbd hval hag hA =>
    cases hv
    cases hT
    obtain ⟨gt0, rfl⟩ : ∃ gt, instL gt = GT := ⟨_, instL_surj hGT.shape⟩
    obtain ⟨e1, h1⟩ := clo_type_of (P := P) (gt := gt0) hO.toSoundRest (instAgree_refl _) hb hag
    rw [show env_subst O [] = [] by simp [env_subst]] at e1 h1
    rw [erase_all_subst_none] at e1 h1
    refine ⟨e1, gt0, instances_ok_of_gtOk hGT, ?_⟩
    rw [← e1, tcE_erased' hb]
    refine (Inox.QEquiv.type_of_ctx_congr P gt0 hO.toSoundRest _ b _ _ fun x hx => ?_).trans h1
    suffices h : ctx_type (append_params (zip_params (param_ids ps) (erase_all (param_types ps))) []) x =
        ctx_type (append_params (zip_params (param_ids ps) (erase_all (param_types ps))) (eCtx Γ)) x by
      rwa [append_params_nil] at h
    refine (ctx_type_append_congr (show (param_ids ps).length = (erase_all (param_types ps)).length by
      rw [erase_all_len, param_ids_types_len]) fun hm => ?_)
    rw [ctx_type_eCtx]
    cases hg : ibVarTy Γ x with
    | none => rfl
    | some T =>
      obtain ⟨a, ha⟩ := (hbd x (by simp [occurs_free, hm, hx])).1 (by rw [hg]; rfl)
      simp [lookup_var] at ha

/-- A closure that Inox types in the empty environment is one that the semantics admits. -/
theorem admissible_of_has_type {O : Oracle} (hO : O.Sound) {P : Program} (hTW : O.Answered) {T : Ty} {v : Value}
    (hT : isArrow T = true) (h : O.has_type P (.Env [] []) v T = true) :
    admissible O P (O.lambdas P) T v = true := by
  cases T <;> simp [isArrow] at hT
  all_goals
    (rw [(hTW.so hO).has_type] at h <;> try twf)
    cases v with
    | ClosureV ps b e =>
      simp only [Bool.and_eq_true] at h
      have ha := h.2.2
      rw [show env_types (.Env [] []) = [] from rfl, Inox.Bridge.resolve_empty hO] at ha
      exact admissible_of_admitted ha
    | _ => simp at h

/-- Where interpretations are of the types of their functions, the instances of uninterpreted functions at
the types that the input declares are accepted, with instances of the functions that their interpretations
call. -/
theorem unint_inst {O : Oracle} (hO : O.Sound) {R : InputRead} [hI : InterpsOk O R]
    (hTW : O.TypingWF R.program) {f : Id} {tps ts : List Ty} {u : Ty}
    (hq : (Callee.UninterpretedFun f, tps, ts, u) ∈ unintInsts R.unintTys) :
    ∃ gt, instances_ok R.program gt gt = true ∧ Inst.Interp f tps ts u ∈ gt := by
  obtain ⟨rfl, hp, e1, e2, T, hf, hT, hE⟩ := unintInsts_mem hq
  obtain ⟨hC, hex, hty⟩ := hI.typed
  obtain ⟨S, ⟨-, hS⟩, hSd, -⟩ := hI.fit
  obtain ⟨ps0, pts0, r0, b0, hm0⟩ := hex f T hf
  obtain ⟨i, hl⟩ := lookup_interpretation_some hm0
  obtain ⟨hm, ps, pts, r, b, rfl⟩ := lookup_interpretation_mem hl
  obtain ⟨-, ht, -⟩ := hty f [] T hf [] ps pts r b hm rfl
  simp only [List.zip_nil_left, tyAt_nil] at ht
  obtain ⟨-, h1, h2⟩ := hS _ _ _ _ _ _ hm
  rw [hSd f (List.any_eq_true.mpr ⟨_, hf, beq_self_eq_true _⟩)] at h1 h2
  simp only [hp, List.zip_nil_left, List.lookup_nil] at h1 h2
  replace h1 : erase_all pts = ts := by rw [h1, e1]; exact esubsts_nil _
  replace h2 : erase r = u := by rw [h2, e2, esubst_none, erase_erase]
  obtain ⟨-, -, hv⟩ := tcv_of_admissible hO.toSoundRest (admissible_of_has_type hO hTW.toAnswered hT ht)
  obtain ⟨hty', gt, hgt, hb⟩ := body_of_tcv hO hv rfl hE
  have hfit := fit_of_types _ hty'
  rw [param_ids_interpParams] at hb hfit
  refine ⟨_, instances_ok_cons (i := .Interp f [] ts u) hgt ?_, List.mem_cons_self⟩
  have h3 : erase_all ts = ts := by rw [← h1, erase_all_erase_all]
  have h4 : erase u = u := by rw [← h2, erase_erase]
  simp only [instances_ok, InputRead.program, declared_types, erase_all, hl, hfit, h1, h2, h3, h4, is_type,
    decide_true, Bool.true_and, Bool.and_true]
  rw [show type_of (Program.Program R.funs R.ctors R.sorts R.interps _ _) gt [] (zip_params ps ts) b =
    some u from hb]
  simp [h4]

/-- The functions of the program are not in `unintInsts`. -/
theorem unintInsts_interp {us : List (Id × List Id × Ty)} {q : Callee × List Ty × List Ty × Ty}
    (h : q ∈ unintInsts us) : ∃ f, q.1 = .UninterpretedFun f := by
  obtain ⟨⟨g, _, _⟩, -, he⟩ := List.mem_filterMap.mp h
  dsimp only at he
  split at he <;> cases he <;> exact ⟨_, rfl⟩

/-- **The instances that a checker reads without interpretations** (`InstsOf`) are among those that
`instances-ok` accepts in a model whose interpretations are of the types of their functions. -/
theorem instsOf_ok {O : Oracle} (hO : O.Sound) {R : InputRead} [InterpsOk O R]
    (hTW : O.TypingWF R.program) : InstsExt R := by
  intro gt h
  let U : InterpSigs := (unintInsts R.unintTys).filterMap fun
    | (.UninterpretedFun f, tps, ts, u) => some (f, tps, ts, u)
    | _ => none
  have hU : Interped R.program U := by
    intro f tps ts u hm
    obtain ⟨⟨g, _, _, _⟩, hq, he⟩ := List.mem_filterMap.mp hm
    cases g <;> cases he
    exact unint_inst hO hTW hq
  obtain ⟨g, hg, hm⟩ := hU.all
  have hs : ∀ i ∈ gt, i ∈ gt ++ g := fun i hi => List.mem_append_left _ hi
  have hd1 : ∀ i ∈ gt, InstDecl R.program i := fun i hi => by
    have hi' := h i hi
    cases i with
    | Instance | Assumption => exact instDecl_of_ok hi'
    | Interp f tps ts u =>
      exact instDecl_of_all hg _ (hm _ (List.mem_map.mpr ⟨_, List.mem_filterMap.mpr ⟨_, hi', rfl⟩, rfl⟩))
  have hdg := instDecl_of_all hg
  have hd : ∀ i ∈ gt ++ g, InstDecl R.program i := fun i hi => (List.mem_append.1 hi).elim (hd1 i) (hdg i)
  have hA := instAgree_of_decl hd1 hd hs
  have hB := instAgree_of_decl hdg hd fun i hi => List.mem_append_right _ hi
  refine ⟨gt ++ g, instances_ok_of_forall fun i hi => ?_, hA, hs⟩
  rcases List.mem_append.mp hi with hi | hi
  · have hi' := h i hi
    cases i with
    | Instance | Assumption => exact instances_ok_mono hA _ hi'
    | Interp f tps ts u =>
      exact instances_ok_mono hB _ (instances_ok_mem hg _
        (hm _ (List.mem_map.mpr ⟨_, List.mem_filterMap.mpr ⟨_, hi', rfl⟩, rfl⟩)))
  · exact instances_ok_mono hB _ (instances_ok_mem hg i hi)

/-- **The interpretations of the uninterpreted functions of `keptFns` are the same as themselves as
functions**, and its functions of the program have values at arguments that are, where the classes go by
results, in a model whose interpretations are of the types of their functions. -/
theorem keptFns_ok [ByResults] {O : Oracle} (hO : O.Sound) {R : InputRead} [KeepsAdmitted O R.program] [hI : InterpsOk O R]
    (hTW : O.TypingWF R.program) (on : ByResults.on) (hR : ResultsOk O R.program) :
    KeptFnsOk O R.program (keptFns R) := by
  refine ⟨?_, fun f θ As h tys hθ xs hx => keepsCalls_ok hO hTW on hR.told hI.typed.1
    (stepGt_ext (instsOf_ok hO hTW)) h hθ hx⟩
  intro f Ts U h
  simp only [keptFns] at h
  split at h
  swap
  · cases h
  next g T hf =>
  have hm := List.mem_of_find?_eq_some hf
  obtain rfl : g = f := by simpa using List.find?_some hf
  split at h
  swap
  · cases h
  next Ts' U' hE =>
  split at h
  swap
  · cases h
  next hc =>
  cases h
  simp only [Bool.and_eq_true, Bool.or_eq_true] at hc
  obtain ⟨⟨hT, hp⟩, hc⟩ := hc
  have hp : perTy R.program (.FunctionType Ts U) = true := (perTy_defs _).trans hp
  refine ⟨hp, ?_⟩
  obtain ⟨-, hex, hty⟩ := hI.typed
  obtain ⟨ps0, pts0, r0, b0, hm0⟩ := hex g T hm
  obtain ⟨i, hl⟩ := lookup_interpretation_some hm0
  obtain ⟨hi, ps, pts, r, b, rfl⟩ := lookup_interpretation_mem hl
  obtain ⟨-, ht, -⟩ := hty g [] T hm [] ps pts r b hi rfl
  simp only [List.zip_nil_left, tyAt_nil] at ht
  refine ⟨interpClosure T ps b, ?_, fun n xs v => ?_⟩
  · rcases hc with hc | hc
    · have he : T = .FunctionType Ts U := (toldTy_erase (P := R.program) hc).symm.trans hE
      exact he ▸ (((hR.told.1 T hc) [] _).1 ht).2 on
    · refine hR.loose _ _ (selfFn_res hc) hp ?_ (hE ▸ (funPlain_of_has_type hO hTW hT ht).2)
      rw [← hE, erase_erase]
  · have hl' : lookup_interpretation R.interps g (erase_all (O.resolve_all [] [])) =
        .Ok (.Interpretation g [] ps pts r b) := by
      simpa only [hO.toSoundRest.resolve_all, erase_all] using hl
    exact ⟨callInterp_of_apply hl' (param_ids_interpParams _ _), apply_of_callInterp hl' (param_ids_interpParams _ _)⟩

/-- The instances that the steps of simplifications read are among some that Inox accepts, in a model
whose interpretations are of the types of their functions. -/
theorem stepGt_sub {O : Oracle} (hO : O.Sound) {R : InputRead} [InterpsOk O R]
    (hTW : O.TypingWF R.program) (e : Expr) : GTSub R.program (R.stepGt e) :=
  stepGt_ext (instsOf_ok hO hTW) e

end Inox.Joined
