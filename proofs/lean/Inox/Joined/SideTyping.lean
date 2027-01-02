/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.ValuedFns
public import Inox.Joined.RecValued
public import Inox.Joined.LamSem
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

/-- The variables of `e` that the input types as such, of types without refinements: the semantics gives such a type in one
environment as in every other. -/
def sideTys (R : InputRead) (e : Expr) : List (Id × Ty) :=
  (fvE e).filterMap fun x => match (inTys R).lookup x with
    | some T => if tyBeq (erase T) T then some (x, T) else none
    | none => none

/-- What the input says of the values of the variables of `e`: that its constraints hold, and which
function values have values at every argument, where functions are total, and that the condition `c`
holds. -/
def sideKnown (R : InputRead) (c e : Expr) : Known :=
  Known.assume { queryKnown R.query with funs := if R.total then sideFuns R e else [] } true c

/-- The expression is a lambda. -/
def fnLit : Expr → Bool
  | .Lambda _ _ => true
  | _ => false

/-- The type of the values of the lambda `l` for the semantics where the values of its variables are of the types `S` for the
semantics: that of `tcE` where the semantics gives the types exactly the values of one class with themselves (`toldTy`), as
that of a lambda with the same results in environments of values of one class (`sameB`) is. -/
def lamSem [ByResults] (R : InputRead) (S : List (Id × Ty)) (l : Expr) : Option Ty :=
  let Γ := (fvE l).filterMap fun x => (S.lookup x).map fun T => (x, erase T)
  if ByResults.on && fnLit l &&
      (fvE l).all (fun x => (S.lookup x).any (toldTy ByResults.looses true true R.ctors R.sorts)) &&
      lamClosedIn (fvE (.Lambda [] l)) [] l &&
      sameB (defsProg R.funs R.ctors R.sorts) (instL (lamGtU R l)) (keptFns R) Γ l then
    match tcE R.ctors R.sorts (instL (lamGtU R l)) [] Γ l with
    | some U => if toldTy ByResults.looses true true R.ctors R.sorts U &&
        lamsPure R.ctors R.sorts (instL (lamGtU R l)) [] Γ l then some U else none
    | none => none
  else none

/-- The uninterpreted functions of `R` without type parameters, which have values of the types of their results at arguments of
those of their parameters, for the semantics where functions are total. -/
def unintSems (R : InputRead) : List ValuedCall :=
  R.unintTys.filterMap fun
    | (f, [], .FunctionType Ts U) => some ⟨.UninterpretedFun f, [], Ts, some U⟩
    | _ => none

/-- `sideKnown` with the types of lambdas (`lamSem`), and, where functions are total, the functions that have values at all
arguments that the semantics types and the types of other lambdas (`semKnown`). -/
def sideKnownL [ByResults] (R : InputRead) (c e : Expr) : Known :=
  let K : Known := { sideKnown R c e with lams := fun _ => lamSem R }
  if R.total then semKnown R (instL (lamGtU R e)) 3 { K with calls := unintSems R } else K

/-- The expression has a value wherever its variables have values of their types, which the semantics
takes too where functions are total, and the constraints of the input and the condition `c` hold (`valuedS`). -/
def hasVal [ByResults] (R : InputRead) (c e : Expr) : Bool :=
  valuedS R.funs R.ctors R.sorts (instL (lamGtU R e)) 1000 [] (if R.total then sideTys R e else [])
    (sideKnownL R c e) (sideCtx R e) e

/-- The variables of `e` have values of one class each, and `e` has the same results in environments
of values of one class (`sameB`), as where the classes go by results. -/
def sideSame [ByResults] (R : InputRead) (e : Expr) : Bool :=
  (fvE e).all (fun x => match (inTys R).lookup x with
    | some T => foArg R.ctors R.sorts (erase T) || toldTy ByResults.looses true true R.ctors R.sorts T ||
      selfResTy ByResults.looses R.ctors R.sorts true (erase T) && perTy (defsProg R.funs R.ctors R.sorts) (erase T)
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

theorem ibVarTy_sideCtx {R : InputRead} {xs : List Id} {x : Id} {T : Ty}
    (h : ibVarTy (xs.filterMap fun x => ((inTys R).lookup x).map fun T => (x, erase T)) x = some T) :
    x ∈ xs ∧ ∃ T0, (inTys R).lookup x = some T0 ∧ T = erase T0 := ibVarTy_filterMap h

theorem ibVarTy_sideCtx_of {R : InputRead} {xs : List Id} {x : Id} {T0 : Ty} (hx : x ∈ xs)
    (h : (inTys R).lookup x = some T0) :
    ibVarTy (xs.filterMap fun x => ((inTys R).lookup x).map fun T => (x, erase T)) x =
      some (erase T0) := ibVarTy_filterMap_of hx h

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
    (hR : ResultsOk O R.program) {vs : List Value} (h : InputSolution O R vs) {bs : List Binding}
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
  simp only [Bool.or_eq_true, Bool.and_eq_true] at h1
  rcases h1 with (h1 | h1) | ⟨h1, hp⟩
  · exact (val_fo (P := R.program) (T := erase T0) (foArg_fo h1) (foArg_keys h1) hv1).selfT
  · obtain ⟨w, hw, ht⟩ := inTys_typed h hbs hT0
    rw [hl] at hw; cases hw
    have he : erase T0 = T0 := toldTy_erase (P := R.program) h1
    rw [he]
    exact ((hR.told.1 _ h1 _ _).1 ht).selfT
  · exact (show CVal O R.program (erase T0) v from
      ⟨hv1, fun _ => hR.loose _ _ h1 ((perTy_defs _).trans hp) (erase_erase _) hv1⟩).selfT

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
  refine ⟨?_, hq.vals, hq.trues, hq.lams, hq.calls, hq.tvals⟩
  dsimp only
  split
  · next ht => exact sideFuns_ok hO hTW ht h hbs e
  · exact fun _ _ _ hf => by simp at hf

/-- The variables of `sideTys` have values of their types for the semantics, where functions are
total. -/
theorem sideTys_ok (hO : O.Sound) {R : InputRead} (hTW : O.TypingWF R.program)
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
  refine ⟨w, hw, ?_⟩
  have := hTW.respecting _ _ (sq_erased (P := R.program) (tyBeq_eq _ _ hin) [] bs w)
  simp only [Oracle.answer] at this
  rw [this]; exact ht

/-- `lamSem` gives the type of the values of a lambda. -/
theorem lamSem_ok [ByResults] (hO : O.Sound) {R : InputRead} [KeepsAdmitted O R.program] [InterpsOk O R]
    (hTW : O.TypingWF R.program) (hR : ByResults.on → ResultsOk O R.program) {S : List (Id × Ty)} {l : Expr} {T : Ty}
    {vs : List Binding} (h : lamSem R S l = some T) (hS : TysV O R.program S vs) :
    ∃ v m, eval O R.program true m (.Env [] vs) l = .Ok v ∧ O.has_type R.program (.Env [] []) v T = true := by
  simp only [lamSem] at h
  split at h
  rotate_left
  · cases h
  next hc =>
  simp only [Bool.and_eq_true] at hc
  obtain ⟨⟨⟨⟨on, hl⟩, hv⟩, hcl⟩, hsm⟩ := hc
  split at h
  rotate_left
  · cases h
  next U hU₀ =>
  split at h
  rotate_left
  · cases h
  next hc =>
  cases h
  simp only [Bool.and_eq_true] at hc
  obtain ⟨hTo, hp⟩ := hc
  have hR := hR on
  -- the values of the variables are of one class with themselves
  have hvar : ∀ x ∈ fvE l, ∃ T v, S.lookup x = some T ∧ erase T = T ∧ lookup_var vs x = .Ok v ∧ CVal O R.program T v := by
    intro x hx
    obtain ⟨T, hT, ht⟩ := Option.any_eq_true _ _ |>.mp (List.all_eq_true.mp hv x hx)
    obtain ⟨v, hv, hvt⟩ := hS.2 x T hT
    exact ⟨T, v, hT, toldTy_erase (P := R.program) ht, hv, (hR.told.1 T ht [] v).1 hvt⟩
  generalize hΓ : ((fvE l).filterMap fun x => (S.lookup x).map fun T => (x, erase T)) = Γ at hsm hU₀ hp
  have hlk : ∀ {x T}, ibVarTy Γ x = some T → x ∈ fvE l ∧ ∃ T0, S.lookup x = some T0 ∧ T = erase T0 := by
    subst hΓ
    exact fun h => ibVarTy_filterMap h
  have hof : ∀ {x T0}, x ∈ fvE l → S.lookup x = some T0 → ibVarTy Γ x = some (erase T0) := by
    subst hΓ
    exact fun h1 h2 => ibVarTy_filterMap_of h1 h2
  have hV : CtxV O R.program Γ vs := by
    intro x T a hx ha
    obtain ⟨hm, T0, hT0, rfl⟩ := hlk hx
    obtain ⟨T1, v1, hT1, he, hl, hv1⟩ := hvar x hm
    rw [hT0] at hT1; cases hT1
    rw [ha] at hl; cases hl
    rw [erase_erase, he]; exact hv1.1
  have hB : CtxBound Γ vs l := by
    intro x hx
    have hm := fvE_sound _ hx
    obtain ⟨T1, v1, hT1, -, hl, -⟩ := hvar x hm
    exact ⟨fun _ => ⟨v1, hl⟩, fun _ => by rw [hof hm hT1]; rfl⟩
  have hE : EnvSame O R.program Γ vs vs := by
    intro x T hx
    obtain ⟨hm, T0, hT0, rfl⟩ := hlk hx
    obtain ⟨T1, v, hT1, he, hl, hv1⟩ := hvar x hm
    rw [hT0] at hT1; cases hT1
    refine .inl ⟨v, v, hl, hl, .step (cstep_self ?_)⟩
    rw [erase_erase, he]
    exact hv1.selfT
  obtain ⟨gt, hgt, hA, hin⟩ := lamGtU_ext (instsOf_ok hO hTW) l
  have hU := tcE_mono hA _ _ _ hU₀
  have hL₀ := KeepsAdmitted.lamsOk_sub (O := O) hO hin.gt hp
  have hGT := gtOk_of_instances_ok hgt
  obtain ⟨v, hm⟩ : ∃ v, eval O R.program true 0 (.Env [] vs) l = .Ok v := by
    cases l <;> simp [fnLit] at hl
    exact ⟨_, by rw [eval]⟩
  have hB' : CtxBound Γ vs (.Lambda [] l) := fun x hx =>
    hB x (by simpa [occurs_free, occurs_free_params, mem_id, param_ids] using hx)
  replace hsm : sameB R.program _ _ _ _ = true := (sameB_defs _ _).trans hsm
  obtain ⟨_, _, _, hc⟩ := (evalSame_of_check on hO hTW hin (keptFns_ok hO hTW on hR) hU₀ hL₀ hsm).nil hGT hU
    hB' hB' hE hm
  exact ⟨v, 0, hm, (hR.told.1 _ hTo [] v).2 (toldTy_erase (P := R.program) hTo ▸ (csame_val hc).1)⟩

/-- The functions of `unintSems` have such values. -/
theorem unintSems_ok (hO : O.Sound) {R : InputRead} (hTW : O.TypingWF R.program) (htot : R.total = true)
    (hit : R.InterpsTyped O) : ValuedCalls O R.program (unintSems R) := by
  intro q hq tps tys xs hθ hxs hxT
  obtain ⟨⟨f, tps', T⟩, hm, hq⟩ := List.mem_filterMap.mp hq
  split at hq
  swap
  · cases hq
  next f' Ts U he =>
  cases he
  cases hq
  obtain rfl : tps = [] := by
    cases tps with
    | nil => rfl
    | cons => simp [Intended.resolveA] at hθ
  obtain ⟨ps0, _, _, b0, hi0⟩ := hit.2.1 _ _ hm
  obtain ⟨i, hl⟩ := lookup_interpretation_some hi0
  obtain ⟨hi, ids, _, _, b, rfl⟩ := lookup_interpretation_mem hl
  have ht := (hit.2.2 _ _ _ hm [] ids _ _ b hi rfl).2.1
  simp only [List.zip_nil_left, tyAt_nil] at ht
  have hft : TotalFns R.program := by simp [InputRead.program, TotalFns, htot]
  have hav : O.have_types R.program (.Env [] []) xs Ts = true :=
    (Inox.Lowered.have_types_iff hO hTW.toAnswered).mpr hxT
  obtain ⟨-, -, -, hv, -, hfh, hfr, -⟩ := (Inox.Lowered.has_type_fn hO hTW.toAnswered).mp ht
  obtain ⟨n, r, hr⟩ := terminates_apply hO hTW.toAnswered hft hfr hav
  refine ⟨n, r, ?_, fun U hU => by cases hU; exact Inox.Lowered.function_has_type_apply hO hTW.toAnswered hfh hr hav⟩
  simp only [calledAt]
  rw [← callInterp_no_tys hO.toSoundRest]
  exact callInterp_of_apply (by simpa only [hO.resolve_all, erase_all] using hl) (param_ids_interpParams _ _) hr

/-- What `sideKnownL` says holds in every solution of the input where the condition does. -/
theorem sideKnownL_ok [ByResults] (hO : O.Sound) {R : InputRead} [KeepsAdmitted O R.program] [InterpsOk O R]
    (hRsp : O.Respects) (hTW : O.TypingWF R.program) (hR : ByResults.on → ResultsOk O R.program)
    {vs : List Value} (h : InputSolution O R vs) {bs : List Binding}
    (hbs : bind_all (R.vars.map Prod.fst) vs = .Ok bs) {c : Expr}
    (hc : ∃ k, feval noGraph O R.program k (.Env [] bs) c = .Ok (.BoolV true)) (e : Expr) :
    KnownV (.none O) O R.program [] (sideKnownL R c e) bs :=
  by
  have hK := sideKnown_ok hO hTW h hbs hc e
  have hL : ∀ (C : List (Bool × Expr)) S l T us τ, lamSem R S l = some T → S ≠ [] → TysV O R.program S us → τ = [] ∨ τ = [] →
      (∀ p ∈ C, ∃ m, eval O R.program true m (.Env τ us) p.2 = .Ok (.BoolV p.1)) →
      ∃ v m, eval O R.program true m (.Env τ us) l = .Ok v ∧ O.has_type R.program (.Env [] []) v T = true :=
    fun _ _ _ _ _ τ hl _ hS hτ _ => by
      obtain rfl : τ = [] := hτ.elim id id
      exact lamSem_ok hO hTW hR hl hS
  unfold sideKnownL
  dsimp only
  split
  · next htot =>
    obtain ⟨gt, hgt, hA, -⟩ := lamGtU_ext (instsOf_ok hO hTW) e
    exact semKnown_ok hO hRsp hTW htot ⟨_, gtOk_of_instances_ok hgt, hA⟩ 3
      ⟨hK.funs, hK.vals, hK.trues, hL, unintSems_ok hO hTW htot InterpsOk.typed, hK.tvals⟩
  · exact ⟨hK.funs, hK.vals, hK.trues, hL, hK.calls, hK.tvals⟩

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
    (sideKnownL_ok hO hRsp hTW hR h hbs hc e)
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
  have hE := sideCtx_same hO hTW (hR on) h hbs hv hs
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

/-- The functions that have values at every argument of the given types: the uninterpreted ones of `sideUnints`,
and those of the program whose recursion ends (`recCallees`), whether functions are total or not. -/
def sideCalls (R : InputRead) (GT : List (Callee × List Ty × List Ty × Ty)) : List (Callee × List Ty × List Ty) :=
  recCallees R.funs R.ctors R.sorts GT 100 (sideUnints R)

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
  have hT := ite_none_some hT
  obtain ⟨V, hb, he⟩ := Option.map_eq_some_iff.mp hT
  cases he
  simp only [erase, Ty.FunctionType.injEq, erase_all_erase_all] at hE
  obtain ⟨rfl, -⟩ := hE
  exact lamsAt_apply (tys := []) hGT hb hB.trim (ctxV_trim hV _) tyAgree_nil
    (((KeepsAdmitted.lamsOk_sub hO hGT hp).root (Γ0 := []) (vs0 := vs) (.inr tysOk_nil)).at .lam hb
      tyAgree_nil hB.trim (ctxV_trim hV _)
      (rooted_self.at fun x hx => Inox.Canon.lookup_sort_trim hx vs))

/-- The body of the lambda of the parameters `ps` and the body `b` always has a value (`valuedIn`) where the
parameters are of the types `Ts`, what `K` says of the captured variables holds, and the
functions of `sideCalls` have values at every argument. -/
def lamValuedB (R : InputRead) (Γ : List (Id × Ty)) (K : Known) (ps : List Param) (b : Expr)
    (Ts : List Ty) : Bool :=
  (param_ids ps).length == Ts.length &&
    valuedIn (sideCalls R (R.stepGt (.Lambda ps b))) R.funs R.ctors R.sorts (R.stepGt (.Lambda ps b)) noRich 1000 false []
      (K.keep fun x => (fvE (.Lambda ps b)).contains x && !mem_id x (param_ids ps)) ((param_ids ps).zip Ts ++ Γ) b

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

/-- The functions of `sideCalls` have values at every such argument. -/
theorem sideCalls_ok (hO : O.Sound) {R : InputRead} [KeepsAdmitted O R.program] [InterpsOk O R] (hTW : O.TypingWF R.program)
    {GT : List (Callee × List Ty × List Ty × Ty)} (hGT : GTSub R.program GT) :
    CallsV O R.program (fun T v => FoTy R.program T ∧ TCV O R.program T v) (sideCalls R GT) :=
  recCallees_ok (evalOk_of_sound hO) hGT 100
    (sideUnints_ok InterpsOk.typed hO.toSoundRest fun htot h hsh hxs => typed_total hO hTW htot h hsh hxs)

/-- The body of a type-checked lambda of `lamValuedB` has a value at values of the types of its parameters. -/
theorem lamValuedB_ok (hO : O.Sound) {R : InputRead} [KeepsAdmitted O R.program] [InterpsOk O R]
    (hTW : O.TypingWF R.program) {Γ : List (Id × Ty)} {K : Known} {ps : List Param} {b : Expr}
    {Ts : List Ty} {U T : Ty} {bs : List Binding} (h : lamValuedB R Γ K ps b Ts = true)
    (hT : tcE R.ctors R.sorts (R.stepGt (.Lambda ps b)) [] Γ (.Lambda ps b) = some T)
    (hE : erase T = .FunctionType Ts U)
    (hp : lamsPure R.ctors R.sorts (R.stepGt (.Lambda ps b)) [] Γ (.Lambda ps b) = true)
    (hV : CtxV O R.program Γ bs) (hB : CtxBound Γ bs (.Lambda ps b))
    (hF : KnownV (.none O) O R.program [] K bs) {ys : List Value} (hyt : TCVL O R.program Ts ys) :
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
  -- what is known of the variables is known of those that the closure captures
  have hKs : ∀ cs, bind_all (param_ids ps) ys = .Ok cs → KnownV (.admitted O R.program) O R.program []
      (K.keep fun x => (fvE (.Lambda ps b)).contains x && !mem_id x (param_ids ps))
      (append_env cs (sort_bindings (trim_vars (.Lambda ps b) [] bs))) := fun cs hcs => by
    have hK' := knownV_keep hF (q := fun x => (fvE (.Lambda ps b)).contains x && !mem_id x (param_ids ps))
      (vs' := append_env cs (sort_bindings (trim_vars (.Lambda ps b) [] bs))) fun x hx => by
        simp only [Bool.and_eq_true, List.contains_iff_mem, Bool.not_eq_true'] at hx
        rw [Inox.Bridge.lookup_bind_not _ hcs fun hm => by rw [Inox.Canon.mem_id_iff.mpr hm] at hx; cases hx.2]
        exact Inox.Canon.lookup_sort_trim (fvE_complete _ hx.1) bs
    exact ⟨fun f As w hf hw xs hx => hK'.funs f As w hf hw xs hx.weak, hK'.vals, hK'.trues, hK'.lams, hK'.calls, hK'.tvals⟩
  obtain ⟨a, ⟨k, hk⟩, -⟩ := valuedIn_sound (evalOk_of_sound hO)
    (sideCalls_ok hO hTW hGT) hGT
    rich_none _ _ ⟨.inr rfl, fun _ => rfl⟩ tyAgree_nil _ _ b (append_env cs (sort_bindings (trim_vars (.Lambda ps b) [] bs))) hk
    (lamsAt_body hO hGT hT hE hp hV hB) (Rooted.bind ⟨[], rfl, fun _ _ => rfl⟩ hl hcs)
    (ctxV_bind (ctxV_trim hV _) (by rw [hTs]; exact hyt) hcs)
    (CtxBound.bind hl hcs fun x h1 h2 => hB.trim x (by simp [occurs_free, h1, h2]))
    (hKs cs hcs) (fun h => by cases h)
  exact ⟨a, k, cs, hcs, hk⟩

/-- A function value of the expression `e` always has a value (`hasIn`), where the constraints and the
condition `c` hold: it calls and applies functions only where these say that they have a value. -/
def sideHas (R : InputRead) (c e : Expr) (Ts : List Ty) : Bool :=
  sideVars R e && lamsPure R.ctors R.sorts (R.stepGt e) [] (sideCtx R e) e &&
    hasIn (sideCalls R (R.stepGt e)) R.funs R.ctors R.sorts (R.stepGt e) 1000 [] (sideKnown R c e) (sideCtx R e) e [Ts]

/-- A function value of `sideHas` has a value at arguments of the types of its parameters, also where functions are
partial. -/
theorem side_has (hO : O.Sound) {R : InputRead} [KeepsAdmitted O R.program] [InterpsOk O R] (hTW : O.TypingWF R.program)
    {vs : List Value} (h : InputSolution O R vs) {bs : List Binding} (hbs : bind_all (R.vars.map Prod.fst) vs = .Ok bs)
    {c : Expr} (hc : ∃ k, feval noGraph O R.program k (.Env [] bs) c = .Ok (.BoolV true))
    {e : Expr} {Ts : List Ty} (he : sideHas R c e Ts = true) {v : Value} {m : Int}
    (hev : feval noGraph O R.program m (.Env [] bs) e = .Ok v) {ys : List Value} (hyt : TCVL O R.program Ts ys) :
    ∃ a, Has O R.program v ys a := by
  simp only [sideHas, Bool.and_eq_true] at he
  obtain ⟨⟨hs, hp⟩, he⟩ := he
  obtain ⟨hV, hB⟩ := sideCtx_ok hO hTW h hbs hs
  have hGT := stepGt_sub hO hTW e
  have hK := sideKnown_ok hO hTW h hbs hc e
  have hv := Inox.Truth.feval_sound_guarded hO hTW hev
  obtain ⟨a, ha, -⟩ := hasIn_sound hO (evalOk_of_sound hO) hGT rich_none _
    (sideCalls_ok hO hTW hGT)
    ⟨.inr rfl, fun _ => rfl⟩ tyAgree_nil _ _ e _ bs he ((KeepsAdmitted.lamsOk_sub hO hGT hp).root (.inr tysOk_nil)) rooted_self hV hB
    ⟨fun f As w hf hw xs hx => hK.funs f As w hf hw xs hx.weak, hK.vals, hK.trues, hK.lams, hK.calls, hK.tvals⟩ hv ys hyt
  exact ⟨a, ha⟩

/-- The function value of `e`, of `sideTy` at `FunctionType Ts U`, has a value at every argument,
where functions are total and the classes don't go by results: `e` is a variable of the type, or an expression of `totS`, where the
semantics types the parameters, of `inTy`, and the variables of the input, or one of `sideHas`, which may call the
functions of `sideCalls` too. -/
def sideTotal [ByResults] (R : InputRead) (c e : Expr) (Ts : List Ty) (U : Ty) : Bool :=
  (match e with
  | .Variable x => ((inTys R).lookup x).any fun T => Inox.Lowered.tyEq 100 T (.FunctionType Ts U)
  | _ => false) ||
  Ts.all (inTy R.program) &&
    (totS R.funs R.ctors R.sorts (instL (lamGtU R e)) 1000 [] (sideTys R e) (sideKnownL R c e) (sideCtx R e)
      e Ts || sideHas R c e Ts)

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
theorem side_total [ByResults] (hO : O.Sound) (hRsp : O.Respects) {R : InputRead} [KeepsAdmitted O R.program] [InterpsOk O R] (hTW : O.TypingWF R.program)
    (htot : R.total = true) (hR : ByResults.on → ResultsOk O R.program)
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
        (fun x T a hx ha => (hV x T a hx ha).weak) hB (sideKnownL_ok hO hRsp hTW hR h hbs hc e)
        (sideTys_ok hO hTW htot h hbs e) (Inox.Truth.feval_sound_guarded hO hTW hev) ys hyt.weak
        ((Inox.Lowered.have_types_iff hO hTW).2 (have_types_inTy hO hTW hTs bs [] hyh))
    · exact side_has hO hTW h hbs hc he hev hyt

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
