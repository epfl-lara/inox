/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.DiffInput
public import Inox.Joined.FreeVarsComplete
public import Inox.Joined.HasTypeTcv
public import Inox.Joined.LamInstances
public import Inox.Joined.PerCheck
public import Inox.Joined.TotalFun
public import Inox.Joined.QueryKnown
public import Inox.Joined.LamsPure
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

namespace Inox.Joined

open Inox.Semantics Inox.Bridge Inox.Classes

/-- The variables of the input with the types that Inox gives them. -/
def inTys (R : InputRead) : List (Id × Ty) := R.vars.map fun p => (p.1, R.tyOf p.1 p.2)

/-- The types of the free variables of `e`, erased. -/
def sideCtx (R : InputRead) (e : Expr) : List (Id × Ty) :=
  (fvE e).filterMap fun x => ((inTys R).lookup x).map fun T => (x, erase T)

/-- The free variables of `e` are variables of the input whose values are those of type-checked
closures: of types of functions, or of `HasTyOk` whose data types have the typing of their
equalities (`eqCovB`). -/
def sideVars (R : InputRead) (e : Expr) : Bool :=
  (fvE e).all fun x => match (inTys R).lookup x with
    | some T => isArrow T || (hasTyFieldsB R.program && HasTyOk R.sorts T && eqCovB R.program (erase T))
    | none => false

/-- `Sh`, as a check. -/
def shB (P : Program) (T : Ty) : Bool := shTy (pSs P) (shSorts (pCs P) (pSs P)) true (fun _ => true) T

/-- The variables of `e` of function values that the input types as such, with the types of their
parameters: where functions are total, they have values at every argument. -/
def sideFuns (R : InputRead) (e : Expr) : List (Id × List Ty) :=
  (fvE e).filterMap fun x => match (inTys R).lookup x with
    | some (.FunctionType Ts _) => if Ts.all (shB R.program) then some (x, Ts) else none
    | _ => none

/-- The variables of `e` that the input types as such, of types of `inTy`. -/
def sideTys [ByResults] (R : InputRead) (e : Expr) : List (Id × Ty) :=
  (fvE e).filterMap fun x => match (inTys R).lookup x with
    | some T => if inTy R.program T then some (x, T) else none
    | none => none

/-- What the input says of the values of the variables of `e`: that its constraints hold, and which
function values have values at every argument, where functions are total, and that the condition `c`
holds. -/
def sideKnown (R : InputRead) (c e : Expr) : Known :=
  Known.assume { queryKnown R.query with funs := if R.total then sideFuns R e else [] } true c

/-- The expression has a value wherever its variables have values of their types, which the semantics
takes too where functions are total, and the constraints of the input and the condition `c` hold (`valuedS`). -/
def hasVal [ByResults] (R : InputRead) (c e : Expr) : Bool :=
  valuedS R.funs R.ctors R.sorts (instL (lamGtU R e)) 1000 [] (if R.total then sideTys R e else [])
    (sideKnown R c e) (sideCtx R e) e

/-- The variables of `e` have values of one class each, and `e` has the same results in environments
of values of one class (`sameB`), as where the classes go by results. -/
def sideSame [ByResults] (R : InputRead) (e : Expr) : Bool :=
  (fvE e).all (fun x => match (inTys R).lookup x with
    | some T => foArg R.ctors R.sorts (erase T) || toldTy ByResults.looses true true R.ctors R.sorts T
    | none => false) &&
  lamClosedIn (fvE (.Lambda [] e)) [] e && sameB (defsProg R.funs R.ctors R.sorts) (instL (lamGtU R e)) (keptFns R) (sideCtx R e) e

/-- The expression `e` of the variables of the input has a value of the type `T`, that the classes
of the codes speak of, where the condition `c` holds. -/
def sideTy [ByResults] (R : InputRead) (c e : Expr) (T : Ty) : Bool :=
  sideVars R e && (!ByResults.on || sideSame R e) && hasVal R c e &&
    match tcE R.ctors R.sorts (instL (lamGtU R e)) [] (sideCtx R e) e with
    | some U => Inox.Lowered.tyEq 100 (erase U) T &&
      lamsPure R.ctors R.sorts (instL (lamGtU R e)) [] (sideCtx R e) e
    | none => false

theorem ibVarTy_sideCtx {R : InputRead} : ∀ {xs : List Id} {x : Id} {T : Ty},
    ibVarTy (xs.filterMap fun x => ((inTys R).lookup x).map fun T => (x, erase T)) x = some T →
    x ∈ xs ∧ ∃ T0, (inTys R).lookup x = some T0 ∧ T = erase T0
  | [], _, _, h => by simp [ibVarTy] at h
  | y :: ys, x, T, h => by
    cases hy : (inTys R).lookup y with
    | none =>
      simp only [List.filterMap_cons, hy, Option.map_none] at h
      obtain ⟨h1, h2⟩ := ibVarTy_sideCtx h
      exact ⟨.tail _ h1, h2⟩
    | some T0 =>
      simp only [List.filterMap_cons, hy, Option.map_some, ibVarTy] at h
      split at h
      · next he => subst he; cases h; exact ⟨.head _, T0, hy, rfl⟩
      · obtain ⟨h1, h2⟩ := ibVarTy_sideCtx h
        exact ⟨.tail _ h1, h2⟩

theorem ibVarTy_sideCtx_of {R : InputRead} : ∀ {xs : List Id} {x : Id} {T0 : Ty}, x ∈ xs →
    (inTys R).lookup x = some T0 →
    ibVarTy (xs.filterMap fun x => ((inTys R).lookup x).map fun T => (x, erase T)) x =
      some (erase T0)
  | y :: ys, x, T0, hx, h => by
    by_cases hxy : x = y
    · subst hxy
      simp only [List.filterMap_cons, h, Option.map_some, ibVarTy, ite_true]
    · have ih := ibVarTy_sideCtx_of (R := R) ((List.mem_cons.mp hx).resolve_left hxy) h
      cases hy : (inTys R).lookup y with
      | none => simpa only [List.filterMap_cons, hy, Option.map_none] using ih
      | some T1 => simpa only [List.filterMap_cons, hy, Option.map_some, ibVarTy, ite_eq_right hxy] using ih

variable {O : Oracle}

/-- The values of the variables of the input, in a solution, as Inox types them. -/
theorem inTys_typed {R : InputRead} {vs : List Value} (h : InputSolution O R vs) {bs : List Binding}
    (hbs : bind_all (R.vars.map Prod.fst) vs = .Ok bs) {x : Id} {T : Ty}
    (hx : (inTys R).lookup x = some T) :
    ∃ v, lookup_var bs x = .Ok v ∧ O.has_type R.program (.Env [] bs) v T = true := by
  obtain ⟨w, hw, hQ⟩ := bind_lookup_typed (Q := fun v T =>
      O.has_type R.program (Env.Env [] (R.bindsOf vs)) v T = true)
    (inTys R) vs bs (by rw [inTys, List.map_map]; exact hbs)
    (by
      rw [inTys, List.map_map]
      exact h.1.imp fun _ _ hv => by rcases hv with hv | hv; exacts [hv.2.1, hv.1])
    x T hx
  rw [bindsOf_eq hbs] at hQ
  exact ⟨w, hw, hQ⟩

/-- The values of the free variables of an expression of `sideVars`, in a solution. -/
theorem sideVars_typed (hO : O.Sound) {R : InputRead} [KeepsAdmitted O R.program] (hTW : O.TypingWF R.program)
    {vs : List Value} (h : InputSolution O R vs) {bs : List Binding}
    (hbs : bind_all (R.vars.map Prod.fst) vs = .Ok bs) {e : Expr} (hv : sideVars R e = true)
    {x : Id} (hx : x ∈ fvE e) :
    ∃ T v, (inTys R).lookup x = some T ∧ lookup_var bs x = .Ok v ∧
      TCV O R.program (erase T) v := by
  have h1 := List.all_eq_true.mp hv x hx
  split at h1
  · next T hT =>
    obtain ⟨v, hl, ht⟩ := inTys_typed h hbs hT
    refine ⟨T, v, hT, hl, ?_⟩
    simp only [Bool.or_eq_true, Bool.and_eq_true] at h1
    rcases h1 with ha | ⟨⟨hf, hk⟩, hq⟩
    · exact (funPlain_of_has_type hO hTW ha ht).2
    · exact tcv_of_has_type_nil hO hTW (hasTyFieldsB_ok hf) hk (eqCovB_ok hq) ht
  · cases h1

/-- The bindings of a solution are of the types of `sideCtx`, and bind the free variables that it
has. -/
theorem sideCtx_ok (hO : O.Sound) {R : InputRead} [KeepsAdmitted O R.program] (hTW : O.TypingWF R.program)
    {vs : List Value} (h : InputSolution O R vs) {bs : List Binding}
    (hbs : bind_all (R.vars.map Prod.fst) vs = .Ok bs) {e : Expr} (hv : sideVars R e = true) :
    CtxV O R.program (sideCtx R e) bs ∧ CtxBound (sideCtx R e) bs e := by
  have hvars := fun {x} => sideVars_typed (x := x) hO hTW h hbs hv
  refine ⟨fun x T a hx ha => ?_, fun x hx => ?_⟩
  · obtain ⟨hm, T0, hT0, rfl⟩ := ibVarTy_sideCtx hx
    obtain ⟨T1, v1, hT1, hl, hv1⟩ := hvars hm
    rw [hT0] at hT1; cases hT1
    rw [ha] at hl; cases hl
    rwa [erase_erase]
  · have hm := fvE_sound _ hx
    obtain ⟨T1, v1, hT1, hl, -⟩ := hvars hm
    exact ⟨fun _ => ⟨v1, hl⟩, fun _ => by rw [sideCtx, ibVarTy_sideCtx_of hm hT1]; rfl⟩

/-- The bindings of a solution have values of one class each for the variables of `sideSame`. -/
theorem sideCtx_same [ByResults] (hO : O.Sound) {R : InputRead} [KeepsAdmitted O R.program] (hTW : O.TypingWF R.program)
    (hR : ResTold O R.program) {vs : List Value} (h : InputSolution O R vs) {bs : List Binding}
    (hbs : bind_all (R.vars.map Prod.fst) vs = .Ok bs) {e : Expr} (hv : sideVars R e = true)
    (hs : sideSame R e = true) : EnvSame O R.program (sideCtx R e) bs bs := by
  intro x T hx
  obtain ⟨hm, T0, hT0, rfl⟩ := ibVarTy_sideCtx hx
  obtain ⟨T1, v, hT1, hl, hv1⟩ := sideVars_typed hO hTW h hbs hv hm
  rw [hT0] at hT1; cases hT1
  refine .inl ⟨v, v, hl, hl, .step (cstep_self ?_)⟩
  rw [erase_erase]
  simp only [sideSame, Bool.and_eq_true] at hs
  have h1 := List.all_eq_true.mp hs.1.1 x hm
  rw [hT0] at h1
  simp only [Bool.or_eq_true] at h1
  rcases h1 with h1 | h1
  · exact (val_fo (P := R.program) (T := erase T0) (foArg_fo h1) (foArg_keys h1) hv1).selfT
  · obtain ⟨w, hw, ht⟩ := inTys_typed h hbs hT0
    rw [hl] at hw; cases hw
    have he : erase T0 = T0 := toldTy_erase (P := R.program) h1
    rw [he]
    exact ((hR _ h1 _ _).1 ht).selfT

/-- A variable that the input types as a function value has a value at every argument of the types
of its parameters, where functions are total. -/
theorem inTys_total (hO : O.Sound) {R : InputRead} [KeepsAdmitted O R.program] (hTW : O.TypingWF R.program)
    (htot : R.total = true) {vs : List Value} (h : InputSolution O R vs) {bs : List Binding}
    (hbs : bind_all (R.vars.map Prod.fst) vs = .Ok bs) {x : Id} {Ts : List Ty} {U : Ty}
    (hx : (inTys R).lookup x = some (.FunctionType Ts U))
    {w : Value} (hw : lookup_var bs x = .Ok w) {ys : List Value}
    (hh : O.have_types R.program (.Env [] bs) ys Ts = true) :
    ∃ a, Has O R.program w ys a := by
  obtain ⟨w', hw', ht⟩ := inTys_typed h hbs hx
  rw [hw] at hw'; cases hw'
  have hP : R.program = .Program R.funs R.ctors R.sorts R.interps
      (if R.extEq then .ExtensionalEquality else .NoFunctionEquality) .TotalFunctions := by
    simp [InputRead.program, htot]
  rw [hP] at ht hh hTW ⊢
  exact has_of_total hO hTW ht hh

/-- The function values of `sideFuns` have values at every argument, where functions are total. -/
theorem sideFuns_ok (hO : O.Sound) {R : InputRead} [KeepsAdmitted O R.program] (hTW : O.TypingWF R.program)
    (htot : R.total = true) {vs : List Value} (h : InputSolution O R vs) {bs : List Binding}
    (hbs : bind_all (R.vars.map Prod.fst) vs = .Ok bs) (e : Expr) :
    FunsV (.none O) O R.program (sideFuns R e) bs := by
  intro f As w hf hw xs hx
  obtain ⟨y, -, hy⟩ := List.mem_filterMap.mp (Inox.Lowered.mem_of_lookup hf)
  split at hy
  rotate_left
  · cases hy
  next As' U' hT =>
  split at hy
  rotate_left
  · cases hy
  next hsh =>
  cases hy
  replace hsh : ∀ T ∈ As, Sh R.program T := List.all_eq_true.mp hsh
  exact inTys_total hO hTW htot h hbs hT hw
    ((have_types_sh hO hTW hsh bs xs).2 (tcvl_sh hO hsh hx))

/-- What `sideKnown` says holds in every solution of the input where the condition does. -/
theorem sideKnown_ok (hO : O.Sound) {R : InputRead} [KeepsAdmitted O R.program] (hTW : O.TypingWF R.program)
    {vs : List Value} (h : InputSolution O R vs) {bs : List Binding}
    (hbs : bind_all (R.vars.map Prod.fst) vs = .Ok bs) {c : Expr}
    (hc : ∃ k, feval noGraph O R.program k (.Env [] bs) c = .Ok (.BoolV true)) (e : Expr) :
    KnownV (.none O) O R.program [] (sideKnown R c e) bs := by
  obtain ⟨k, hc⟩ := hc
  refine knownV_assume ?_ (Inox.Truth.feval_sound_guarded hO hTW hc)
  have hq : KnownV (.none O) O R.program [] (queryKnown R.query) bs := by
    obtain ⟨-, bs', hbs', hq⟩ := h
    rw [hbs] at hbs'
    cases hbs'
    exact queryKnown_ok hO hTW.toAnswered hq
  refine ⟨?_, hq.vals, hq.trues⟩
  dsimp only
  split
  · next ht => exact sideFuns_ok hO hTW ht h hbs e
  · exact fun _ _ _ hf => by simp at hf

/-- The variables of `sideTys` have values of their types for the semantics, where functions are
total. -/
theorem sideTys_ok [ByResults] (hO : O.Sound) {R : InputRead} (hTW : O.TypingWF R.program)
    (htot : R.total = true) {vs : List Value} (h : InputSolution O R vs) {bs : List Binding}
    (hbs : bind_all (R.vars.map Prod.fst) vs = .Ok bs) (e : Expr) :
    TysV O R.program (sideTys R e) bs := by
  refine ⟨fun _ => ⟨hO, hTW, by simp [InputRead.program, TotalFns, htot]⟩, fun x T hx => ?_⟩
  obtain ⟨y, hy, he⟩ := List.mem_filterMap.mp (Inox.Lowered.mem_of_lookup hx)
  split at he
  rotate_left
  · cases he
  next T' hT =>
  split at he
  rotate_left
  · cases he
  next hin =>
  cases he
  obtain ⟨w, hw, ht⟩ := inTys_typed h hbs hT
  have ht := (have_types_inTy hO hTW (Ts := [T]) (xs := [w]) (by simpa using hin) bs []
    (by simp [(Inox.Lowered.have_types_iff hO hTW), ht]))
  cases ht with | cons ht _ => exact ⟨w, hw, ht⟩

/-- An expression of `sideTy` has a value, of the type, in every solution of the input where the
condition holds. -/
theorem side_value [ByResults] (hO : O.Sound) (hRsp : O.Respects) {R : InputRead} [KeepsAdmitted O R.program] [InterpsOk O R]
    (hTW : O.TypingWF R.program)
    {vs : List Value} (h : InputSolution O R vs) {bs : List Binding}
    (hbs : bind_all (R.vars.map Prod.fst) vs = .Ok bs) {c : Expr}
    (hc : ∃ k, feval noGraph O R.program k (.Env [] bs) c = .Ok (.BoolV true)) {e : Expr} {T : Ty}
    (hR : ByResults.on → ResultsOk O R.program) (he : sideTy R c e T = true) :
    ∃ v m, feval noGraph O R.program m (.Env [] bs) e = .Ok v ∧ CVal O R.program T v := by
  simp only [sideTy, Bool.and_eq_true] at he
  obtain ⟨⟨⟨hv, hon⟩, hval⟩, ht⟩ := he
  split at ht
  rotate_left
  · cases ht
  next U hU₀ =>
  simp only [Bool.and_eq_true] at ht
  obtain ⟨ht, hp⟩ := ht
  obtain ⟨gt, hgt, hA, hin⟩ := lamGtU_ext (instsOf_ok hO hTW) e
  have hU := tcE_mono hA _ _ _ hU₀
  have hL₀ := KeepsAdmitted.lamsOk_sub (O := O) hO hin.gt hp
  replace hp := lamsPure_mono (P := R.program) hA hU₀ hp
  rw [← Inox.Lowered.tyEq_eq _ _ _ ht]
  obtain ⟨hV, hB⟩ := sideCtx_ok hO hTW h hbs hv
  have hGT := gtOk_of_instances_ok hgt
  obtain ⟨v, ⟨m, hm⟩, -⟩ := valuedS_sound (A := .none O) (evalOk_of_sound hO) ⟨_, hGT, hA⟩ _ tyAgree_nil (.inl fun _ _ _ => trivial) _ _ _ e bs hval
    ((lamsOk_none (O := O)).root (.inl fun _ _ _ => trivial)) rooted_self (fun x T a hx ha => (hV x T a hx ha).weak) hB
    (sideKnown_ok hO hTW h hbs hc e)
    (by split
        · next ht => exact sideTys_ok hO hTW ht h hbs e
        · exact tysV_nil)
  have : CollsOk (.admitted O R.program) (O.withAnswers O.answer) R.program :=
    KeepsAdmitted.collsWith hTW.consistentC
  refine ⟨v, m, Inox.Complete.feval_of_eval hO hRsp hTW hm,
    eval_with_tcva hO O.answer hGT hU (KeepsAdmitted.lamsOk hO hGT hp) hV hB
      tyAgree_nil (.inr tysOk_nil) (n := m) (tys := []) (by rw [eval_with_answer]; exact hm), fun on => ?_⟩
  -- where the classes go by results, it is of one class with itself
  have hs : sideSame R e = true := by simpa [on] using hon
  have hB' : CtxBound (sideCtx R e) bs (.Lambda [] e) := fun x hx =>
    hB x (by simpa [occurs_free, occurs_free_params, mem_id, param_ids] using hx)
  have hE := sideCtx_same hO hTW (hR on).told h hbs hv hs
  simp only [sideSame, Bool.and_eq_true] at hs
  replace hs := (⟨hs.1, (sameB_defs _ _).trans hs.2⟩ : _ ∧ sameB R.program _ _ _ _ = true)
  obtain ⟨_, _, _, hc⟩ := (evalSame_of_check on hO hTW hin (keptFns_ok hO hTW on (hR on)) hU₀ hL₀ hs.2).nil hGT hU
    hB' hB' hE hm
  exact (csame_val hc).1.2 on

/-- The condition that holds. -/
def noCond : Expr := .And []

theorem noCond_holds {O : Oracle} {P : Program} {bs : List Binding} :
    ∃ k, feval noGraph O P k (.Env [] bs) noCond = .Ok (.BoolV true) :=
  ⟨0, by rw [noCond, fevalA, feval_andA]⟩

/-- The uninterpreted functions of `R` without type parameters whose types say, where functions are total,
that they have values at every argument of the types of their parameters, with these types. -/
def sideUnints (R : InputRead) : List (Callee × List Ty × List Ty) :=
  if R.total then R.unintTys.filterMap fun
    | (f, [], .FunctionType Ts _) => if Ts.all (shB R.program) then some (.UninterpretedFun f, [], Ts) else none
    | _ => none
  else []

/-- The functions of `sideUnints` have values at every such argument, where the function values of these
types do. -/
theorem sideUnints_ok {R : InputRead} {Rv : Ty → Value → Prop} (hit : R.InterpsTyped O) {O' : Oracle} (hO' : O'.SoundRest)
    (hv : ∀ {v : Value} {Ts : List Ty} {U : Ty} {xs : List Value}, R.total = true →
      O.has_type R.program (.Env [] []) v (.FunctionType Ts U) = true →
      (∀ T ∈ Ts, shB R.program T = true) → TCVL O' R.program Ts xs → ∃ a, Has O' R.program v xs a) :
    CallsV O' R.program Rv (sideUnints R) := by
  intro q hq xs hxs _
  unfold sideUnints at hq
  split at hq
  swap
  · cases hq
  next htot =>
  obtain ⟨⟨f, tps, T⟩, hm, hq⟩ := List.mem_filterMap.mp hq
  split at hq
  swap
  · cases hq
  next f' Ts U he =>
  cases he
  split at hq
  swap
  · cases hq
  next hsh =>
  cases hq
  obtain ⟨ps0, _, _, b0, hi0⟩ := hit.2.1 _ _ hm
  obtain ⟨i, hl⟩ := lookup_interpretation_some hi0
  obtain ⟨hi, ids, _, _, b, rfl⟩ := lookup_interpretation_mem hl
  have ht := (hit.2.2 _ _ _ hm [] ids _ _ b hi rfl).2.1
  simp only [List.zip_nil_left, tyAt_nil] at ht
  obtain ⟨a, n, ha⟩ := hv htot ht (List.all_eq_true.mp hsh) hxs
  refine ⟨n, a, ?_⟩
  simp only [calleeCall]
  exact callInterp_of_apply (by simpa only [hO'.resolve_all, erase_all] using hl) (param_ids_interpParams _ _) ha

/-- The lambdas in the body of a lambda of `lamsPure` are ones that the semantics admits, where the
variables of the body have values of their types and the others those of the closure of the lambda. -/
theorem lamsAt_body {P : Program} (hO : O.Sound) [KeepsAdmitted O P]
    {GT : List (Callee × List Ty × List Ty × Ty)} (hGT : GTSub P GT) {Γ : List (Id × Ty)}
    {ps : List Param} {b : Expr} {Ts : List Ty} {U T : Ty} {vs : List Binding}
    (hT : tcE (pCs P) (pSs P) GT [] Γ (.Lambda ps b) = some T)
    (hE : erase T = .FunctionType Ts U)
    (hp : lamsPure (pCs P) (pSs P) GT [] Γ (.Lambda ps b) = true)
    (hV : CtxV O P Γ vs) (hB : CtxBound Γ vs (.Lambda ps b)) :
    LamsAt (.admitted O P) P GT [] Γ [] (sort_bindings (trim_vars (.Lambda ps b) [] vs))
      ((param_ids ps).zip Ts ++ Γ) b := by
  simp only [tcE] at hT
  obtain ⟨V, hb, he⟩ := Option.map_eq_some_iff.mp hT
  cases he
  simp only [erase, Ty.FunctionType.injEq, erase_all_erase_all] at hE
  obtain ⟨rfl, -⟩ := hE
  exact lamsAt_apply (tys := []) hGT hb hB.trim (ctxV_trim hV _) tyAgree_nil
    (((KeepsAdmitted.lamsOk_sub hO hGT hp).root (Γ0 := []) (vs0 := vs) (.inr tysOk_nil)).at .lam hb
      tyAgree_nil hB.trim (ctxV_trim hV _)
      (rooted_self.at fun x hx => Inox.Canon.lookup_sort_trim hx vs))

/-- The body of the lambda of the parameters `ps` and the body `b` always has a value (`valuedIn`) where the
parameters are of the types `Ts`, the function variables of `F` have values at every argument, and so do the
uninterpreted functions of `sideUnints`. -/
def lamValuedB (R : InputRead) (Γ : List (Id × Ty)) (F : List (Id × List Ty)) (ps : List Param) (b : Expr)
    (Ts : List Ty) : Bool :=
  (param_ids ps).length == Ts.length &&
    valuedIn (sideUnints R) R.funs R.ctors R.sorts (R.stepGt (.Lambda ps b)) noRich 1000 false []
      { funs := F.filter fun p => !mem_id p.1 (param_ids ps) } ((param_ids ps).zip Ts ++ Γ) b

/-- A function value that Inox types has a value at every argument of the types of its parameters, where
functions are total. -/
theorem typed_total (hO : O.Sound) {R : InputRead} [KeepsAdmitted O R.program] (hTW : O.TypingWF R.program)
    (htot : R.total = true) {E : List Binding} {v : Value} {Ts : List Ty} {U : Ty}
    (h : O.has_type R.program (.Env [] E) v (.FunctionType Ts U) = true)
    (hTs : ∀ T ∈ Ts, shB R.program T = true) {xs : List Value} (hxs : TCVL O R.program Ts xs) :
    ∃ a, Has O R.program v xs a := by
  have hP : R.program = .Program R.funs R.ctors R.sorts R.interps
      (if R.extEq then .ExtensionalEquality else .NoFunctionEquality) .TotalFunctions := by
    simp [InputRead.program, htot]
  have hh := (have_types_sh hO hTW hTs E xs).2 hxs
  rw [hP] at h hh hTW ⊢
  exact has_of_total hO hTW h hh

/-- The body of a type-checked lambda of `lamValuedB` has a value at values of the types of its parameters. -/
theorem lamValuedB_ok (hO : O.Sound) {R : InputRead} [KeepsAdmitted O R.program] [InterpsOk O R]
    (hTW : O.TypingWF R.program) {Γ : List (Id × Ty)} {F : List (Id × List Ty)} {ps : List Param} {b : Expr}
    {Ts : List Ty} {U T : Ty} {bs : List Binding} (h : lamValuedB R Γ F ps b Ts = true)
    (hT : tcE R.ctors R.sorts (R.stepGt (.Lambda ps b)) [] Γ (.Lambda ps b) = some T)
    (hE : erase T = .FunctionType Ts U)
    (hp : lamsPure R.ctors R.sorts (R.stepGt (.Lambda ps b)) [] Γ (.Lambda ps b) = true)
    (hV : CtxV O R.program Γ bs) (hB : CtxBound Γ bs (.Lambda ps b))
    (hF : FunsV (.none O) O R.program F bs) {ys : List Value} (hyt : TCVL O R.program Ts ys) :
    ∃ a k cs, bind_all (param_ids ps) ys = .Ok cs ∧ eval O R.program true k
      (.Env [] (append_env cs (sort_bindings (trim_vars (.Lambda ps b) [] bs)))) b = .Ok a := by
  simp only [lamValuedB, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨hl, hk⟩ := h
  obtain ⟨cs, hcs⟩ := Inox.Lowered.bind_all_ok' (hl.trans (tcvl_length hyt))
  have hTs : erase_all Ts = Ts := by
    have := erase_erase T
    rw [hE] at this
    simp only [erase, Ty.FunctionType.injEq] at this
    exact this.1
  have hGT := stepGt_sub hO hTW (.Lambda ps b)
  obtain ⟨a, ⟨k, hk⟩, -⟩ := valuedIn_sound (evalOk_of_sound hO)
    (sideUnints_ok InterpsOk.typed hO.toSoundRest fun htot h hsh hxs => typed_total hO hTW htot h hsh hxs) hGT
    rich_none _ _ ⟨.inr rfl, fun _ => rfl⟩ tyAgree_nil _ _ b (append_env cs (sort_bindings (trim_vars (.Lambda ps b) [] bs))) hk
    (lamsAt_body hO hGT hT hE hp hV hB) (Rooted.bind ⟨[], rfl, fun _ _ => rfl⟩ hl hcs)
    (ctxV_bind (ctxV_trim hV _) (by rw [hTs]; exact hyt) hcs)
    (CtxBound.bind hl hcs fun x h1 h2 => hB.trim x (by simp [occurs_free, h1, h2]))
    (knownV_funs (funsV_bind (fun f As w hf hw xs hx => hF f As w hf (lookup_trim_ok hw).2 xs hx.weak) hcs
      (q := fun f => !mem_id f (param_ids ps)) fun f hf hm => by
        simp [Inox.Canon.mem_id_iff.mpr hm] at hf)) (fun h => by cases h)
  exact ⟨a, k, cs, hcs, hk⟩

/-- The function value of `e`, of `sideTy` at `FunctionType Ts U`, has a value at every argument,
where functions are total and the classes don't go by results: `e` is a variable of the type, or an expression of `totS`, where the
semantics types the parameters, of `inTy`, and the variables of the input, or a lambda whose body always has a value
where it may call the uninterpreted functions of `sideUnints` too. -/
def sideTotal [ByResults] (R : InputRead) (c e : Expr) (Ts : List Ty) (U : Ty) : Bool :=
  (match e with
  | .Variable x => ((inTys R).lookup x).any fun T => Inox.Lowered.tyEq 100 T (.FunctionType Ts U)
  | _ => false) ||
  Ts.all (inTy R.program) &&
    (totS R.funs R.ctors R.sorts (instL (lamGtU R e)) 1000 [] (sideTys R e) (sideKnown R c e) (sideCtx R e)
      e Ts ||
    match e with
    | .Lambda ps b => lamValuedB R (sideCtx R e) (sideFuns R e) ps b Ts &&
        ((tcE R.ctors R.sorts (R.stepGt e) [] (sideCtx R e) e).map erase).any (Inox.Lowered.tyEq 1000 · (.FunctionType Ts U)) &&
        lamsPure R.ctors R.sorts (R.stepGt e) [] (sideCtx R e) e
    | _ => false)

/-- Where the classes go by results, a function value that they speak of has a value at every such
argument, where the functions of the type are total. -/
theorem val_total [ByResults] (on : ByResults.on) {P : Program} (htot : TotalFns P) {Ts : List Ty}
    {U : Ty} (hl : ByResults.looseT (.FunctionType Ts U) = false) {v : Value} (hv : CVal O P (.FunctionType Ts U) v) {ys : List Value} (hy : CVals O P Ts ys) :
    ∃ a, Has O P v ys a := by
  have h := perT_fn (hv.2 on)
  obtain ⟨n, r, hr⟩ := (h.2.2 ys ys (hy.2 on)).1 ⟨htot, hl⟩
  exact ⟨r, n, hr⟩

/-- A function value of `sideTotal` has a value at arguments of the types of its parameters, where
functions are total. -/
theorem side_total [ByResults] (hO : O.Sound) {R : InputRead} [KeepsAdmitted O R.program] [InterpsOk O R] (hTW : O.TypingWF R.program)
    (htot : R.total = true)
    {vs : List Value} (h : InputSolution O R vs) {bs : List Binding}
    (hbs : bind_all (R.vars.map Prod.fst) vs = .Ok bs) {c : Expr}
    (hc : ∃ k, feval noGraph O R.program k (.Env [] bs) c = .Ok (.BoolV true)) {e : Expr}
    {Ts : List Ty} {U : Ty}
    (hs : sideVars R e = true) (he : sideTotal R c e Ts U = true) {v : Value}
    {m : Int}
    (hev : feval noGraph O R.program m (.Env [] bs) e = .Ok v)
    {ys : List Value} (hyt : TCVL O R.program Ts ys)
    (hyh : O.have_types R.program (.Env [] bs) ys Ts = true) :
    ∃ a, Has O R.program v ys a := by
  simp only [sideTotal, Bool.or_eq_true, Bool.and_eq_true] at he
  rcases he with he | ⟨hTs, he⟩
  · split at he
    · next x =>
      obtain ⟨T, hT, he⟩ := (Option.any_eq_true _ _).mp he
      rw [Inox.Lowered.tyEq_eq _ _ _ he] at hT
      simp only [fevalA, env_vars] at hev
      exact inTys_total hO hTW htot h hbs hT hev hyh
    · cases he
  · replace hTs : ∀ T ∈ Ts, inTy R.program T = true := List.all_eq_true.mp hTs
    obtain ⟨hV, hB⟩ := sideCtx_ok hO hTW h hbs hs
    rcases he with he | he
    · exact totS_sound (evalOk_of_sound hO) hO hTW (by simp [InputRead.program, TotalFns, htot])
        ((lamGtU_ext (instsOf_ok hO hTW) e).elim fun _ h => ⟨_, gtOk_of_instances_ok h.1, h.2.1⟩)
        (fun T hT => inTy_erase (hTs T hT)) _ tyAgree_nil _ _ _ e bs he
        (fun x T a hx ha => (hV x T a hx ha).weak) hB (sideKnown_ok hO hTW h hbs hc e)
        (sideTys_ok hO hTW htot h hbs e) (Inox.Truth.feval_sound_guarded hO hTW hev) ys hyt.weak
        ((Inox.Lowered.have_types_iff hO hTW).2 (have_types_inTy hO hTW hTs bs [] hyh))
    · split at he
      swap
      · cases he
      next ps b =>
      simp only [Bool.and_eq_true, Option.any_eq_true, Option.map_eq_some_iff] at he
      obtain ⟨⟨he, _, ⟨T, hT, rfl⟩, hE⟩, hp⟩ := he
      simp only [fevalA, Result.Ok.injEq] at hev
      subst hev
      obtain ⟨a, k, cs, hcs, hk⟩ := lamValuedB_ok hO hTW he hT (Inox.Lowered.tyEq_eq _ _ _ hE) hp hV hB
        (sideFuns_ok hO hTW htot h hbs _) hyt
      refine ⟨a, max k 0 + 1, ?_⟩
      have hn : ¬ (max k 0 + 1 ≤ 0) := by omega
      simp only [apply, capture, hn, hcs, ↓reduceDIte, add_sub_cancel_right]
      exact eval_up (evalOk_of_sound hO) (le_max_left _ _) hk

/-- An expression of `sideVars` has the same value in bindings that extend those of a solution. -/
theorem side_agree {R : InputRead} {vs : List Value} {bs : List Binding}
    (hbs : bind_all (R.vars.map Prod.fst) vs = .Ok bs) {e : Expr} (hs : sideVars R e = true)
    (cs : List Binding) : Inox.Local.Agree e bs (bs ++ cs) := fun z hz => by
  have h1 := List.all_eq_true.mp hs z (fvE_sound _ hz)
  split at h1
  · next T hT =>
    have hm : z ∈ R.vars.map Prod.fst := by
      obtain ⟨p, hp, he⟩ := List.mem_map.mp (Inox.Lowered.mem_of_lookup hT)
      cases he
      exact List.mem_map.mpr ⟨p, hp, rfl⟩
    obtain ⟨v, hv⟩ := lookup_bind_all_mem hbs z hm
    rw [hv, lookup_append_of_ok hv]
  · cases h1

theorem sideTy_vars [ByResults] {R : InputRead} {c e : Expr} {T : Ty} (h : sideTy R c e T = true) :
    sideVars R e = true := by
  simp only [sideTy, Bool.and_eq_true] at h
  exact h.1.1.1

end Inox.Joined
