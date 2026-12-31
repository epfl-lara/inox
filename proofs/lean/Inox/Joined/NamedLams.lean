/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.NameLams
public import Inox.Joined.Domains
public import Inox.Joined.InlineCalls
public import Inox.Joined.PartsInput
public import Inox.Joined.LamHasType
public import Inox.Joined.LamTyped
public import Inox.Joined.SafeUnints
public import Inox.Joined.TypedHeads
public import Inox.Joined.UnintInstances
import all Inox.FEval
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
# Inputs whose lambdas are named by variables

The input `R.nameLam d` has a variable of a type of function values in the place of a lambda of the
constraints of `R`. Every solution of `R` extends to one of it (`inputSolution_nameLam`), where the
variable has the closure of the lambda, so that `R` has no solution where it has none
(`no_solution_nameLams`). The extended input says nothing of the lambda: neither of its body, nor of
the variables that it captures. So this covers the lambdas that the certificate never applies, whose
captured variables the query leaves out, whatever the types of these variables are.
-/

namespace Inox.Joined

open Inox.Semantics Inox.Bridge Inox.TypedTerms

/-- The variable `x` for the lambda of the parameters `ps` and the body `b`, a function value of the
type `.FunctionType Ts U`. -/
structure NamedLam where
  x : Id
  ps : List Param
  b : Expr
  Ts : List Ty
  U : Ty

/-- The lambda with its variable. -/
def NamedLam.naming (d : NamedLam) : Naming := { x := d.x, lam := .Lambda d.ps d.b }

/-- The constraint `q` after the steps of its simplification that hold, with the propositions that
its lets name, and the bodies of the calls of propositions at type parameters, in their places. -/
def InputRead.steppedOf (R : InputRead) (q : Expr) : Expr :=
  inlineCalls R.funs (R.inlineLets (R.partialOf q))

/-- The input with the variable of `d` in the place of its lambda in the constraints, after their
simplifications. -/
def InputRead.nameLam (R : InputRead) (d : NamedLam) : InputRead :=
  { R.addVars [d.x] [.FunctionType d.Ts d.U] with
    query := R.query.map fun q => d.naming.prop (R.steppedOf q) }

/-- `nameLam` of each of `ds`, one after the other. -/
def InputRead.nameLams (R : InputRead) (ds : List NamedLam) : InputRead := ds.foldl InputRead.nameLam R

/-- The closures of the lambda of `d`, of the variables of `R`, are ones that the typings need
(`Oracle.AdmitNeed`) also where functions are total: the body assumes nothing, and the variables are of
types whose values are type-checked closures or hold none. -/
def namedNeed (R : InputRead) (d : NamedLam) : Bool :=
  (fvE (.Lambda d.ps d.b)).all (fun x => ((inTys R).lookup x).any fun T =>
    tcvTy R.sorts (tcvSorts R.ctors R.sorts) (erase T)) && noAsm R.safe d.b

/-- The body of the lambda of `d` always has a value (`lamValuedB`), where functions are total. -/
def namedTotal (R : InputRead) (d : NamedLam) : Bool :=
  lamValuedB R (sideCtx R (.Lambda d.ps d.b)) { funs := sideFuns R (.Lambda d.ps d.b) } d.ps d.b d.Ts

/-- The lambda of `d` has closures of its type by `lamHead`, whose body may take the function values that
Inox types, those of the variables of `R` too, pass them on and return them. -/
def namedHead (R : InputRead) (d : NamedLam) : Bool :=
  let e := .Lambda d.ps d.b
  let GT := R.stepGt e
  let insts := fun f => GT.filterMap fun q => if q.1 == .DefinedFun f then some q.2.1 else none
  (fvE e).all (fun x => ((inTys R).lookup x).any fun T => !appTy R (erase T) || sameClosed [] T (erase T)) &&
    lamHead R (contractVals R insts) (contractTys R insts) GT 8 [] (sideCtx R e) e

/-- Inox gives the closures of the lambda of `d`, of the variables of `R`, the type of `d`: its
parameters and its results are of types without refinements whose values evaluation tells apart, and
where functions are total, its body always has a value and `namedNeed` holds, or `namedHead` does. -/
def namedTyOk (R : InputRead) (d : NamedLam) : Bool :=
  @sideTy ⟨false, [], []⟩ R noCond (.Lambda d.ps d.b) (.FunctionType d.Ts d.U) &&
  Inox.Lowered.tyEq 1000 (erase (.FunctionType d.Ts d.U)) (.FunctionType d.Ts d.U) &&
  if R.total then
    tcvTys R.sorts (tcvSorts R.ctors R.sorts) d.Ts && congTys R.ctors R.sorts d.Ts &&
      congTy R.ctors R.sorts d.U && totalTy R.ctors R.sorts d.U &&
      namedTotal R d && namedNeed R d || namedHead R d
  else typedPart R.ctors R.sorts (.FunctionType d.Ts d.U)

/-- The variable of `d` is fresh for `R`, and names a lambda of the type of `d`. -/
def namedCheck (R : InputRead) (d : NamedLam) : Bool :=
  namedTyOk R d && !(R.vars.map Prod.fst).contains d.x && (R.funTys.lookup d.x).isNone &&
    R.query.all (fun q => !occurs_free d.x q && !occurs_free d.x (R.steppedOf q)) &&
    R.vars.all (fun q => !occurs_free_type d.x (R.tyOf q.1 q.2)) &&
    closedIn 100 [] (.FunctionType d.Ts d.U)

/-- `namedCheck` of each definition, in the input with the variables of those before it. -/
def namedsCheck (R : InputRead) : List NamedLam → Bool
  | [] => true
  | d :: ds => namedCheck R d && namedsCheck (R.nameLam d) ds

section
variable {O : Oracle}

/-- `has_of_total` for all answers that agree with determination. -/
theorem has_of_total_with (hO : O.Sound) {P' : Program} (hTW : O.TypingWF P')
    {fs : List FunDef} {cs : List Constructor} {ss : List ADTSort} {is : List Interpretation}
    {eq : FunctionEquality} {E : List Binding} {Ts : List Ty} {U : Ty} {f : Value}
    (h : O.has_type (.Program fs cs ss is eq .TotalFunctions) (.Env [] E) f (.FunctionType Ts U) = true)
    {xs : List Value} (hxs : O.have_types (.Program fs cs ss is eq .TotalFunctions) (.Env [] E) xs Ts = true)
    {qa : Question → Bool} (hqa : O.ConsistentC qa) :
    ∃ a, Has (O.withAnswers qa) (.Program fs cs ss is eq .TotalFunctions) f xs a := by
  (rw [(hTW.so hO).has_type] at h <;> try twf)
  cases f <;> simp only [Bool.and_eq_true, Bool.false_eq_true] at h
  obtain ⟨-, ⟨hterm, -⟩, -⟩ := h
  have hd := hTW.true_detC (.function_terminates _ _ _ _) (by simp [Question.IsExt])
    (by simpa only [Oracle.answer] using hterm)
  have hr := hd.rhs hqa
  simp only [Oracle.rhsWith, decide_eq_true_eq] at hr
  have := hr xs
  have hq := hqa.2 _ _ (hTW.true_detC (.have_types _ (.Env [] E) xs Ts) (by simp [Question.IsExt]) hxs)
  simp only [hq, Bool.not_true, Bool.false_or, decide_eq_true_eq] at this
  obtain ⟨n, a, ha⟩ := this
  exact ⟨a, n, by rwa [Inox.QEquiv.apply_with_eq] at ha⟩

/-- The closure of a lambda of `namedTotal` has a value at every argument of the types of its
parameters, for all answers that agree with determination. -/
theorem named_total_with (hO : O.Sound) (hRsp : O.Respects) {R : InputRead} [KeepsAdmitted O R.program] [InterpsOk O R]
    (hTW : O.TypingWF R.program) (htot : R.total = true)
    {vs : List Value} (h : InputSolution O R vs) {bs : List Binding}
    (hbs : bind_all (R.vars.map Prod.fst) vs = .Ok bs) {d : NamedLam} {T : Ty}
    (hs : sideVars R (.Lambda d.ps d.b) = true) (he : namedTotal R d = true)
    (hT : tcE R.ctors R.sorts (R.stepGt (.Lambda d.ps d.b)) [] (sideCtx R (.Lambda d.ps d.b))
      (.Lambda d.ps d.b) = some T) (hE : erase T = .FunctionType d.Ts d.U)
    (hp : lamsPure R.ctors R.sorts (R.stepGt (.Lambda d.ps d.b)) []
      (sideCtx R (.Lambda d.ps d.b)) (.Lambda d.ps d.b) = true)
    {v : Value} {m : Int} (hev : feval noGraph O R.program m (.Env [] bs) (.Lambda d.ps d.b) = .Ok v)
    {ys : List Value} (hyt : TCVL O R.program d.Ts ys)
    {qa : Question → Bool} (hqa : O.ConsistentC qa) :
    ∃ n a, apply_with O qa R.program true n v ys = .Ok a := by
  obtain ⟨hV, hB⟩ := sideCtx_ok hO hTW h hbs hs
  obtain ⟨a, k, cs, hcs, hk⟩ := lamValuedB_ok hO hTW he hT hE hp hV hB (knownV_funs (sideFuns_ok hO hTW htot h hbs _)) hyt
  simp only [fevalA, Result.Ok.injEq] at hev
  subst hev

  have hr := Inox.Truth.feval_sound_guarded_with hO hTW hqa
    (Inox.Complete.feval_of_eval hO hRsp hTW (eval_up (evalOk_of_sound hO) (le_max_left k 0) hk))
  refine ⟨max k 0 + 1, a, ?_⟩
  have hn : ¬ (max k 0 + 1 ≤ 0) := by omega
  simp only [apply_with, capture, hn, hcs, ↓reduceDIte, add_sub_cancel_right]
  exact hr

/-- The closure of a lambda of `namedNeed` in a solution is one that the typings need. -/
theorem named_need (hO : O.Sound) {R : InputRead} [KeepsAdmitted O R.program] [InterpsOk O R] (hTW : O.TypingWF R.program)
    {vs : List Value} (h : InputSolution O R vs) {bs : List Binding}
    (hbs : bind_all (R.vars.map Prod.fst) vs = .Ok bs) {d : NamedLam} (hd : namedNeed R d = true)
    {v : Value} {n : Int} (hv : feval noGraph O R.program n (.Env [] bs) (.Lambda d.ps d.b) = .Ok v) :
    O.AdmitNeed R.program v := by
  by_cases hN : O.AdmitsAll R.program ∨ progPartial R.program = true
  · exact hN.elim .inl fun h => .inr (.inl h)
  simp only [namedNeed, Bool.and_eq_true, List.all_eq_true] at hd
  obtain ⟨hc, hb⟩ := hd
  simp only [fevalA, Result.Ok.injEq] at hv
  subst hv
  refine .inr (.inr (lambda_noAsmV (noAsm_mono (safe_le hO hTW hN) hb) _ fun x w hx hw => ?_))
  obtain ⟨T, hT, hF⟩ : ∃ T, (inTys R).lookup x = some T ∧
      tcvTy R.sorts (tcvSorts R.ctors R.sorts) (erase T) = true := by
    have := hc x (fvE_sound _ hx)
    cases hl : (inTys R).lookup x with
    | none => rw [hl] at this; cases this
    | some T => rw [hl] at this; exact ⟨T, rfl, this⟩
  obtain ⟨w', hw', ht⟩ := inTys_typed h hbs hT
  rw [show lookup_var bs x = .Ok w from hw] at hw'; cases hw'
  exact admitNeed_or (admitNeed_of_typed hO hTW w [] T bs
    (by rw [Inox.QEquiv.resolveT_nil]; exact hF)
    (open_type hTW (openAns_true hTW (by simp [Question.IsExt]) ht))) hN

/-- The closure of a lambda of `namedHead` in a solution is of its type as Inox types it. -/
theorem named_head (hO : O.Sound) (hRsp : O.Respects) {R : InputRead} [KeepsAdmitted O R.program] [InterpsOk O R]
    (hTW : O.TypingWF R.program) {vs : List Value} (h : InputSolution O R vs) {bs : List Binding}
    (hbs : bind_all (R.vars.map Prod.fst) vs = .Ok bs) {d : NamedLam} (hd : namedHead R d = true) {T : Ty}
    (hs : sideVars R (.Lambda d.ps d.b) = true)
    (hT : tcE R.ctors R.sorts (R.stepGt (.Lambda d.ps d.b)) [] (sideCtx R (.Lambda d.ps d.b))
      (.Lambda d.ps d.b) = some T)
    (hp : lamsPure R.ctors R.sorts (R.stepGt (.Lambda d.ps d.b)) []
      (sideCtx R (.Lambda d.ps d.b)) (.Lambda d.ps d.b) = true)
    {v : Value} {m : Int} (hv : feval noGraph O R.program m (.Env [] bs) (.Lambda d.ps d.b) = .Ok v) :
    TypedV O R.program (erase T) v := by
  simp only [namedHead, Bool.and_eq_true, List.all_eq_true, Option.any_eq_true] at hd
  obtain ⟨hc, hl⟩ := hd
  obtain ⟨hV, hB⟩ := sideCtx_ok hO hTW h hbs hs
  have hGT := stepGt_sub hO hTW (.Lambda d.ps d.b)
  have hU : erase T = T := by
    simp only [lamHead, hT, Bool.and_eq_true] at hl
    exact ebeq_sound hl.1.1.1
  rw [hU]
  refine lamHead_sound hO hTW hGT hRsp (contractVals_ok hO hRsp hTW InterpsOk.typed headV_arrow _)
    (contractTys_ok hO hRsp hTW InterpsOk.typed _) 8 [] _ bs _ d.ps d.b T bs 0 v hl hT
    ((KeepsAdmitted.lamsOk_sub hO hGT hp).root (.inr tysOk_nil)) rooted_self tyAgree_nil hV hB (fun x U w hx hw ha E => ?_)
    (by rw [eval]; simpa only [fevalA, capture] using hv)
  obtain ⟨hm, T0, hT0, rfl⟩ := ibVarTy_sideCtx hx
  rw [erase_erase] at ha ⊢
  obtain ⟨T1, hT1, hc⟩ := hc x hm
  rw [hT0] at hT1; cases hT1
  obtain ⟨w', hw', ht⟩ := inTys_typed h hbs hT0
  rw [hw] at hw'; cases hw'
  rw [has_type_sameClosed hTW ((Bool.or_eq_true _ _ ▸ hc).resolve_left (by simp [ha])) bs E] at ht
  exact hTW.true_detC _ (by simp [Question.IsExt]) ht

/-- The lambda of a definition of `namedTyOk` has a closure in every solution of `R`, which Inox gives
the type of the definition. -/
theorem named_value (hO : O.Sound) (hRsp : O.Respects) {R : InputRead} [KeepsAdmitted O R.program] [InterpsOk O R] (hTW : O.TypingWF R.program)
    {vs : List Value} (h : InputSolution O R vs) {bs : List Binding}
    (hbs : bind_all (R.vars.map Prod.fst) vs = .Ok bs) {d : NamedLam} (hd : namedTyOk R d = true) :
    ∃ v, (∀ n, feval noGraph O R.program n (.Env [] bs) (.Lambda d.ps d.b) = .Ok v) ∧
      ∀ E, O.has_type R.program (.Env [] E) v (.FunctionType d.Ts d.U) = true := by
  simp only [namedTyOk, Bool.and_eq_true] at hd
  obtain ⟨⟨hs, hE⟩, hd⟩ := hd
  let : ByResults := ⟨false, [], []⟩
  obtain ⟨v, m, hv, ht⟩ := side_value hO hRsp hTW h hbs noCond_holds (fun on => by cases on) hs
  replace hv : ∀ n, feval noGraph O R.program n (.Env [] bs) (.Lambda d.ps d.b) = .Ok v := fun n => by
    simpa only [fevalA] using hv
  have ht := ht.1
  have hE := Inox.Lowered.tyEq_eq _ _ _ hE
  refine ⟨v, hv, fun E => ?_⟩
  split at hd
  · next htot =>
    have hs' := hs
    simp only [sideTy, Bool.and_eq_true] at hs'
    obtain ⟨-, hs'⟩ := hs'
    split at hs'
    rotate_left
    · cases hs'
    next T hT =>
    simp only [Bool.and_eq_true] at hs'
    rw [instL_lamGtU] at hT hs'
    have hT' := Inox.Lowered.tyEq_eq _ _ _ hs'.1
    rcases Bool.or_eq_true _ _ ▸ hd with hd | hd
    rotate_left
    · have hv' := named_head hO hRsp hTW h hbs hd (sideTy_vars hs) hT hs'.2 (hv 0) E
      rw [hT'] at hv'
      exact hTW.detC _ _ hv'
    simp only [Bool.and_eq_true] at hd
    obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h6⟩, h7⟩ := hd
    have hE' := hE
    simp only [erase, Ty.FunctionType.injEq] at hE'
    obtain ⟨ps, b, e, rfl⟩ := tcv_closure ht
    refine typed_lam_of hO hTW ht (named_need hO hTW h hbs h7 (hv 0)) h1 hE'.1 hE'.2 h2 h3 (.inr h4)
      (fun qa hqa ys hyt => ?_) E
    exact named_total_with hO hRsp hTW htot h hbs (sideTy_vars hs) h6 hT hT' hs'.2 (hv 0) hyt hqa
  · next hpart =>
    exact typed_of_typedPart hO hTW (by simp [InputRead.program, Inox.Typing.PartialFns, hpart]) hd hE E ht

/-- The constraints of `R` hold after the steps of `steppedOf` too, in a solution. -/
theorem stepped_hold (hO : O.Sound) (hEC : O.ExtCoherent) (hRsp : O.Respects) {R : InputRead} [KeepsAdmitted O R.program] [InterpsOk O R] (hTW : O.TypingWF R.program)
    {vs : List Value} (h : InputSolution O R vs) {bs : List Binding}
    (hbs : bind_all (R.vars.map Prod.fst) vs = .Ok bs) {q : Expr} (hq : q ∈ R.query) :
    ∃ n, ftruth noGraph O R.program n (.Env [] bs) (R.steppedOf q) = .Ok true := by
  obtain ⟨hvs, bs', hbs', hsol⟩ := h
  rw [hbs] at hbs'; cases hbs'
  rw [bindsOf_eq hbs] at hvs
  obtain ⟨n, hn⟩ := hsol q hq
  have hr : Inox.Closures.RefinesH O R.program (CtxH O R.program R.ctx) R.varFacts q
      (R.partialOf q) := by
    unfold InputRead.partialOf
    split
    · exact stepsPartialXC_refines (P := R.program) hO hTW hRsp rfl
        (fun h => by simp [InputRead.program, Inox.Closures.funEq, h])
        (fun h => by simp [InputRead.program, Inox.Closures.funEq, h])
        (fun h => by simp [InputRead.program, h, partialFns]) (stepGt_sub hO hTW)
        (stepEv_refines hO hEC hRsp R hTW (stepGt_sub hO hTW)) R.ctx R.varFacts _ q
    · exact Inox.Closures.refinesH_of Inox.Closures.refinesT_refl
  obtain ⟨m, hm⟩ := hr _ _ _ (varFacts_hold (E := fun _ => bs) hO hTW hvs hbs _)
    (ctx_hold (E := fun _ => bs) hO hTW hvs hbs) hn
  exact inlineCalls_truth hO hRsp hTW _
    (Inox.PropLets.inlineProps_sound hO Inox.FLocal.asmC_local _ 1000 _ _ true hm)

/-- Every solution of `R` extends to one of the input where a variable names a lambda of
`namedCheck`: the variable has the closure of the lambda. -/
theorem inputSolution_nameLam (hO : O.Sound) (hEC : O.ExtCoherent) (hRsp : O.Respects) {R : InputRead}
    [KeepsAdmitted O R.program] [InterpsOk O R] (hTW : O.TypingWF R.program) {vs : List Value} (h : InputSolution O R vs) {d : NamedLam}
    (hd : namedCheck R d = true) {bs : List Binding} (hbs : bind_all (R.vars.map Prod.fst) vs = .Ok bs) :
    ∃ v cs, InputSolution O (R.nameLam d) (vs ++ [v]) ∧
      bind_all ((R.nameLam d).vars.map Prod.fst) (vs ++ [v]) = .Ok (bs ++ cs) := by
  simp only [namedCheck, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true',
    Option.isNone_iff_eq_none] at hd
  obtain ⟨⟨⟨⟨⟨hty, h1⟩, h2⟩, h3⟩, h4⟩, -⟩ := hd
  obtain ⟨v, hv, ht⟩ := named_value hO hRsp hTW h hbs hty
  have h1 : d.x ∉ R.vars.map Prod.fst := by simpa using h1
  have hfr : FreshFor R [d.x] := fun w hw => by
    rw [List.mem_singleton.mp hw]; exact ⟨h1, h2, fun q hq => (h3 q hq).1, h4⟩
  obtain ⟨⟨hvs, -⟩, hbs'⟩ := inputSolution_addTyped hTW h (ws := [d.x])
    (Ts := [.FunctionType d.Ts d.U]) (xs := [v]) rfl
    (.cons ⟨fun hf => by simp [isFnTy] at hf, ht⟩ .nil) hfr hbs
  refine ⟨v, _, ⟨hvs, _, hbs', fun q hq => ?_⟩, hbs'⟩
  obtain ⟨q0, hq0, rfl⟩ := List.mem_map.mp hq
  obtain ⟨n, hn⟩ := stepped_hold hO hEC hRsp hTW h hbs hq0
  have hN : d.naming.Holds noGraph O R.program n [] (bs ++ zipBinds [d.x] [v]) :=
    ⟨v, by
        show lookup_var _ d.x = _
        rw [lookup_append_of_ne (keys_bind_all hbs _ h1)]
        simp [zipBinds, lookup_var],
      fun m _ => by
        rw [← hv m]
        exact (Inox.FLocal.feval_local (side_agree hbs (@sideTy_vars ⟨false, [], []⟩ _ _ _ _ (by
          simp only [namedTyOk, Bool.and_eq_true] at hty; exact hty.1.1)) _) m).symm⟩
  refine ⟨n, ?_⟩
  show ftruth noGraph O R.program n _ _ = _
  rw [← Naming.prop_truth hO hN, ← hn]
  refine ((Inox.FLocal.flocal_all Inox.FLocal.asmC_local _).2 _ (Nat.lt_succ_self _) n [] _ _
    fun z hz => ?_).symm
  have hzx : z ∉ [d.x] := fun hm => by
    rw [List.mem_singleton.mp hm, (h3 _ hq0).2] at hz; cases hz
  exact (lookup_append_fresh hbs (lookup_zipBinds_not hzx)).symm

theorem namedTyOk_interps (R : InputRead) (is : List Interpretation) (d : NamedLam) :
    namedTyOk { R with interps := is } d = namedTyOk R d := by
  have h : namedHead { R with interps := is } d = namedHead R d := by
    have h1 : appTy { R with interps := is } = appTy R := by funext T; cases T <;> rfl
    simp only [namedHead, h1, contractVals_interps, contractTys_interps, lamHead_interps]
    rfl
  unfold namedTyOk
  rw [h]
  rfl

theorem namedCheck_interps (R : InputRead) (is : List Interpretation) (d : NamedLam) :
    namedCheck { R with interps := is } d = namedCheck R d := by
  unfold namedCheck
  rw [namedTyOk_interps]
  rfl

theorem namedsCheck_interps (is : List Interpretation) : ∀ (ds : List NamedLam) (R : InputRead),
    namedsCheck { R with interps := is } ds = namedsCheck R ds
  | [], _ => rfl
  | d :: ds, R => by
    simp only [namedsCheck, namedCheck_interps]
    rw [← namedsCheck_interps is ds (R.nameLam d)]
    rfl

theorem nameLams_program : ∀ (ds : List NamedLam) (R : InputRead),
    (R.nameLams ds).program = R.program ∧ (R.nameLams ds).total = R.total
  | [], _ => ⟨rfl, rfl⟩
  | d :: ds, R => nameLams_program ds (R.nameLam d)

theorem nameLams_len : ∀ (ds : List NamedLam) (R : InputRead),
    R.vars.length ≤ (R.nameLams ds).vars.length
  | [], _ => le_rfl
  | d :: ds, R => (show R.vars.length ≤ (R.nameLam d).vars.length by
      simp [InputRead.nameLam, InputRead.addVars]).trans (nameLams_len ds (R.nameLam d))

theorem nameLams_interps (is : List Interpretation) : ∀ (ds : List NamedLam) (R : InputRead),
    InputRead.nameLams { R with interps := is } ds = { R.nameLams ds with interps := is }
  | [], _ => rfl
  | d :: ds, R => nameLams_interps is ds (R.nameLam d)

/-- `R` has no solution, whatever the interpretations of its uninterpreted functions, where the input
with variables in the place of the lambdas of `namedsCheck` has none. The function values of the first `n`
variables of `R` are of `CallsTyped`. -/
theorem no_solution_nameLams (hO : O.Sound) (hEC : O.ExtCoherent) (hRsp : O.Respects) (hTW : ∀ P, O.TypingWF P) {n : Nat}
    {Qv : List Interpretation → Prop} :
    ∀ (ds : List NamedLam) {R : InputRead}, namedsCheck R ds = true → n ≤ R.vars.length →
      (∀ (is : List Interpretation), InterpsOk O { R.nameLams ds with interps := is } →
        KeepsAdmitted O ({ R.nameLams ds with interps := is } : InputRead).program → Qv is →
        ∀ vs, InputRead.CallsTyped O { R.nameLams ds with interps := is } n
            (InputRead.bindsOf { R.nameLams ds with interps := is } vs) →
          ¬ InputSolution O { R.nameLams ds with interps := is } vs) →
      ∀ (is : List Interpretation), InterpsOk O { R with interps := is } →
        KeepsAdmitted O ({ R with interps := is } : InputRead).program → Qv is →
        ∀ vs, InputRead.CallsTyped O { R with interps := is } n
            (InputRead.bindsOf { R with interps := is } vs) →
          ¬ InputSolution O { R with interps := is } vs
  | [], _, _, _, h => h
  | d :: ds, R, hd, hn, h => fun is hit hKA hq vs hcalls hs => by
    simp only [namedsCheck, Bool.and_eq_true] at hd
    obtain ⟨-, bs, hbs, -⟩ := id hs
    obtain ⟨v, cs, hv, hbs'⟩ := inputSolution_nameLam hO hEC hRsp (R := { R with interps := is }) (hTW _) hs
      (d := d) (by rw [namedCheck_interps]; exact hd.1) hbs
    have hvars : (R.nameLam d).vars = R.vars ++ [(d.x, .FunctionType d.Ts d.U)] := rfl
    refine no_solution_nameLams hO hEC hRsp hTW ds (R := R.nameLam d) hd.2
      (by rw [hvars, List.length_append]; omega) h is ⟨hit.typed, hit.fit⟩ hKA hq _ ?_ hv
    rw [show InputRead.bindsOf { R with interps := is } vs = bs from bindsOf_eq hbs] at hcalls
    rw [show InputRead.bindsOf { R.nameLam d with interps := is } (vs ++ [v]) = bs ++ cs from bindsOf_eq hbs']
    refine callsTyped_vars (R := { R with interps := is }) rfl rfl rfl rfl rfl ?_ hbs hcalls
    show (R.nameLam d).vars.take n = R.vars.take n
    rw [hvars, List.take_append_of_le_length hn]

end

/-! ## The lambdas to name -/

/-- The lambdas of the constraints of `R` that capture a variable of the input which the link `L`
gives no variable of the query, or that it relates to no function value of the query, each with a
variable for it and its type, if it type checks. -/
def chooseNamed (R : InputRead) (L : Link) : List NamedLam :=
  let gone (x : Id) : Bool := R.vars.any (·.1 == x) && (L.ρ.lookup x).isNone
  let linked (e : Expr) : Bool := (L.lc ++ L.lm ++ L.lf).any fun q =>
    Inox.Lowered.exprEq 1000 (.Lambda q.2.1 q.2.2.1) e
  let ls := (R.query.flatMap fun q => lamsIn 1000 (R.steppedOf q)).filter fun (ps, b) =>
    (fvE (.Lambda ps b)).any gone || !linked (.Lambda ps b)
  let ls := ls.foldl (fun acc l =>
    if acc.any fun l' => Inox.Lowered.exprEq 1000 (.Lambda l'.1 l'.2) (.Lambda l.1 l.2) then acc else acc ++ [l]) []
  ls.zipIdx.filterMap fun ((ps, b), i) =>
    let e := Expr.Lambda ps b
    match tcE R.ctors R.sorts (R.stepGt e) [] (sideCtx R e) e with
    | some T => match erase T with
      | .FunctionType Ts U => some ⟨"lam$" ++ toString i, ps, b, Ts, U⟩
      | _ => none
    | none => none

end Inox.Joined
