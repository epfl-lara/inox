/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Certify.LamPairs
public import Inox.Joined.LetsSame
public import Inox.Joined.ClassClo
public import Inox.Joined.OneType
public import Inox.Joined.PureTerms
import all Inox.FEval
import all Inox.Rules.LamCheck
import all Inox.Semantics
import all Cpc.Logos
import all Cpc.LogosTerm
import all Cpc.Parser
import all Cpc.SmtEval
import all Cpc.SmtModelDefs
import all Cpc.SmtValueOrder
import all Logos.Parser.Core
import all Logos.Parser.Datatypes
import all Logos.Sexp

@[expose] public section

/-!
# Lambdas that functions create under lets

A lambda that the body of a function creates under lets, such as `let d = 2 * c in fun x => d + x`, has the
code of the lambda whose body has these lets (`letsLam_coded`), which captures variables that the query passes.
So the rules for the equality of lambdas take this one (`letSrc?`).
-/

namespace Inox.Certify

open Eo SmtEval Smtm Logos
open Inox Inox.Bridge Inox.Joined Inox.Lowered Inox.Rules Inox.Model Inox.Semantics
open Inox.Extend Inox.Fresh

set_option linter.unusedSectionVars false
set_option linter.concreteInstances false

variable [ByResults]

/-- The types of the variables that the lambda `s` captures. -/
def LamSrc.ctx (s : LamSrc) (R : InputRead) (L : Link) : List (Id × Ty) :=
  s.caps.filterMap fun p => (capDTy R L (s.kd p.src)).map (p.src, ·)

/-- The lambda `s` is a function from `Ts` to `U`, in the types of the variables that it captures. -/
def LamSrc.typedB (s : LamSrc) (R : InputRead) (L : Link) (Ts : List Ty) (U : Ty) : Bool :=
  ((fvE (.Lambda s.ps s.b)).all fun z => (ibVarTy (s.ctx R L) z).isSome && s.caps.any fun p => p.src == z) &&
  tysBeq (erase_all ((param_types s.ps).map (esubst fun x => ([] : List (Id × Ty)).lookup x))) (erase_all Ts) &&
  lamsPure (pCs R.program) (pSs R.program) (instL (lamGtU R s.b)) [] (s.ctx R L) (.Lambda s.ps s.b) &&
  match tcE (pCs R.program) (pSs R.program) (instL (lamGtU R s.b)) [] ((param_ids s.ps).zip
      (erase_all ((param_types s.ps).map (esubst fun x => ([] : List (Id × Ty)).lookup x))) ++ s.ctx R L)
      s.b with
    | some U' => tyBeq (erase U') (erase U)
    | none => false

/-- `lamSrc?`, and of a lambda that the body of a function creates under lets the one whose body has these,
where its type checks. -/
def letSrc? (R : InputRead) (L : Link) (D : List Data) (Γ : List (Id × Ty)) (n : LamRef) : Option LamSrc :=
  match lamSrc? R L D Γ n, n with
  | some s, _ => some s
  | none, .call sg caps _ _ => match (L.sig R).lams sg.name with
    | some (ps, b, .code h) =>
      let s : LamSrc :=
        ⟨false, ps, letsE ((L.sig R).lamDefs sg.name) b, h, (L.sig R).lamKind sg.name, caps, fun _ => false⟩
      match L.appTy R h with
      | some (.FunctionType Ts U) =>
        if s.okB && resOkB R U && s.typedB R L Ts U then some s else none
      | _ => none
    | _ => none
  | none, .var _ => none

section
variable [inst : Inox.Bridge.FunTyping]

/-- A closure of a lambda that type checks is a value of its type. -/
theorem LamSrc.tcv_of_typed (s : LamSrc) {O : Oracle} (hO : O.Sound) {R : InputRead} [KeepsAdmitted O R.program]
    [InterpsOk O R] (hTW : O.TypingWF R.program) {L : Link} [CloOk R L] (ok : s.okB = true) {Ts : List Ty} {U : Ty}
    (hT : L.appTy R s.h = some (.FunctionType Ts U)) (ht : s.typedB R L Ts U = true) {w v : LiftCap → Value}
    (hw : ∀ p ∈ s.caps, CapVal (L.sig R) (codesT O R.program (linkCd O R.program)) (CodeTy O R L)
      (linkCT O (linkCd O R.program) R L) s.kd p.src (w p) (v p)) :
    TCV O R.program (erase (L.dTy R s.h)) (s.closure w) := by
  simp only [LamSrc.typedB, Bool.and_eq_true] at ht
  obtain ⟨⟨⟨hfb, hTs⟩, hpu⟩, htc⟩ := ht
  rw [List.all_eq_true] at hfb
  have hE := LamSrc.lookup_captured ok w
  have hdT : erase (L.dTy R s.h) = .FunctionType (erase_all Ts) (erase U) := by
    simp only [Link.dTy, hT, Option.getD_some, erase]
  split at htc
  swap
  · cases htc
  next U' hU' =>
  obtain ⟨gt, hgt, hAg, -⟩ := lamGtU_ext (instsOf_ok hO hTW) s.b
  have hGT := gtOk_of_instances_ok hgt
  have hB : CtxBound (s.ctx R L) (env_vars (capture (.Env [] (s.vars w)) (.Lambda s.ps s.b)))
      (.Lambda s.ps s.b) := fun x hx => by
    have h := hfb x (fvE_sound _ hx)
    simp only [Bool.and_eq_true, List.any_eq_true, beq_iff_eq] at h
    obtain ⟨h1, p, hp, rfl⟩ := h
    exact ⟨fun _ => ⟨_, hE p hp⟩, fun _ => h1⟩
  have hV : CtxVA (.admitted O R.program) R.program (s.ctx R L)
      (env_vars (capture (.Env [] (s.vars w)) (.Lambda s.ps s.b))) := fun x T a hx ha => by
    obtain ⟨p, hp, he'⟩ := List.mem_filterMap.mp (ibVarTy_pair hx)
    obtain ⟨T', hT', he'⟩ := Option.map_eq_some_iff.mp he'
    cases he'
    rw [hE p hp] at ha
    cases ha
    exact (tcv_of_cap (hw p hp).1).1 _ hT'
  have hA := (KeepsAdmitted.lamsOk_sub hO ⟨_, hGT, hAg⟩ hpu).lams _ _ _ .lam _ hU' [] _ tyAgree_nil tysOk_nil hB hV
  have := TCVA.clo (hA := ⟨hA⟩) _ hGT [] (s.ctx R L) (tcE_mono hAg _ _ _ hU') hB hV
    tyAgree_nil
  rw [tysBeq_eq _ _ hTs, tyBeq_eq _ _ htc, ← hdT] at this
  exact this

/-- **The call that names a lambda that the body of a function creates has the code of the closures of
the lambda whose body has the lets around it** (`letSrc?`). -/
theorem letSrc_coded {O : Oracle} (hO : O.Sound) (hRsp : O.Respects) {R : InputRead}
    [KeepsAdmitted O R.program] [InterpsOk O R] (hTW : O.TypingWF R.program)
    {r : TermSteps} {L0 L : Link} [CloOk R L]
    {G : Graph} [G.Reads] {vs0 : List Value} (hL : LamsLinked O R r L0 L G vs0)
    (hty : LogosTyping) (hS : SigOk (dataOf r) (sigsR r))
    (hP : ProgTy G O (dataOf r) (sigsR r) (linkProgram R r L0)) {bs : List Binding}
    (hbs : bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst) vs0 =
      .Ok bs)
    (hEnv : EnvTy (dataOf r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query)
      (.Env [] bs)) {M : SmtModel} (hw : model_wf M)
    (hcalls : ∀ m, CallsOk G O (linkProgram R r L0) (dataOf r) (sigsR r) m M)
    (hV : VarsOk (dataOf r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query)
      (.Env [] bs) M) [AppsValued O R r L0 M] {n : LamRef} {u : SmtTerm}
    (h : srcOkB R L (dataOf r) (sigsR r)
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) n = true) {s : LamSrc}
    (hs : letSrc? R L (dataOf r)
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) n = some s)
    (hq : L.jfTy (erase (L.dTy R s.h)) = false)
    (hat : lamSrc? R L (dataOf r)
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) n = some s → s.At R L O (dataOf r) bs M u)
    (hcall : ∀ sg caps defs W, n = .call sg caps defs W →
      u = spine (.UConst (nm sg.name) (sg.toDef (dataOf r)).ty) (caps.map LiftCap.tm) ∧
      (∀ d ∈ defs, __smtx_model_eval M (.eq d.1 d.2) = SmtValue.Boolean true) ∧
      ∀ c ∈ W, CallsBack O R L G (linkProgram R r L0) ∧ Called G O (linkProgram R r L0) (dataOf r) (sigsR r) M c) :
    s.Coded R L O (dataOf r) bs M u := by
  unfold letSrc? at hs
  split at hs
  · next hs' => cases hs; exact (hat hs').coded hq
  swap
  · cases hs
  next sg caps defs W hn =>
  obtain ⟨rfl, hg, hW⟩ := hcall sg caps defs W rfl
  split at hs
  swap
  · cases hs
  next ps b hd hlk =>
  dsimp only at hs
  split at hs
  swap
  · cases hs
  next Ts U hT =>
  split at hs
  swap
  · cases hs
  next hc =>
  simp only [Bool.and_eq_true] at hc
  obtain ⟨⟨ok, hU⟩, htc⟩ := hc
  cases hs
  obtain ⟨w, v, j, hv, hj, hB⟩ := liftedLam_val hO hL hty hS hP hbs hEnv hw hcalls hV h hlk hg hW
  refine ⟨w, v, j, fun p hp => ⟨(hv p hp).1, (hv p hp).2.1, (hv p hp).2.2, fun h => by cases h⟩, hj,
    fun w' v' hw' => ?_⟩
  obtain ⟨B, hBj, hb, hcd⟩ := hB w' v' hw'
  obtain ⟨h1, hcj⟩ := code_of_codesAt hBj hb hcd hq
  have h2 := LamSrc.tcv_of_typed _ hO hTW ok hT htc fun p hp => (hw' p hp).1
  have hdT : erase (L.dTy R hd) = .FunctionType (erase_all Ts) (erase U) := by
    simp only [Link.dTy, hT, Option.getD_some, erase]
  dsimp only at h1 h2 hcj ⊢
  rw [hdT] at h1 h2 hcj ⊢
  rw [← hcj]
  have hcs := (letsFn_csame hO (decides hO hRsp hTW _) hTW (resOkB_spec hU)
    (hL.lifts _ ps b _ hlk).1 h1 h2)
  exact ⟨(csame_self hcs).2, (chainCodeT_eq hcs).symm⟩

end

end Inox.Certify
