/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.DiffInput
public import Inox.Joined.FreeVarsComplete
public import Inox.Joined.HasTypeTcv
public import Inox.Joined.LamInstances
public import Inox.Joined.AlwaysValued
public import Inox.Joined.PerCheck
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
# Expressions of the input that have function values of a type

`sideTy R e T` checks that the expression `e` of the variables of the input has a value of the type
`T` in every solution of the input, a value of type-checked closures (`side_value`): it has a value
since it is a variable or a lambda (`hasVal`), and its type is that of the type checker of closures
(`tcE`) under the types of its variables. `sideTotal R e T` checks that where functions are total,
the function value has a value at every argument (`side_total`): it is that of a variable of the
type, or of a lambda whose body always has a value (`valued`).
-/

namespace Inox.Joined

open Inox.Semantics Inox.Bridge Inox.Classes

/-- The variables of the input with the types that Inox gives them. -/
def inTys (R : InputRead) : List (Id × Ty) := R.vars.map fun p => (p.1, R.tyOf p.1 p.2)

/-- The types of the free variables of `e`, erased. -/
def sideCtx (R : InputRead) (e : Expr) : List (Id × Ty) :=
  (fvE e).filterMap fun x => ((inTys R).lookup x).map fun T => (x, erase T)

/-- The free variables of `e` are variables of the input whose values are those of type-checked
closures: of types of functions, or of `HasTyOk`. -/
def sideVars (R : InputRead) (e : Expr) : Bool :=
  (fvE e).all fun x => match (inTys R).lookup x with
    | some T => isArrow T || (hasTyFieldsB R.program && HasTyOk R.sorts T)
    | none => false

/-- Expressions that have a value wherever their variables do. -/
def hasVal : Expr → Bool
  | .Variable _ | .Lambda _ _ => true
  | _ => false

/-- The variables of `e` have values of one class each, and `e` has the same results in environments
of values of one class (`sameB`), as where the classes go by results. -/
def sideSame (R : InputRead) (e : Expr) : Bool :=
  (fvE e).all (fun x => match (inTys R).lookup x with
    | some T => foTy R.sorts (foSorts R.ctors R.sorts) (erase T) || toldTy true true R.ctors R.sorts T
    | none => false) &&
  lamClosedIn (fvE (.Lambda [] e)) [] e && sameB (defsProg R.funs R.ctors R.sorts) (instL (lamGt R e)) (sideCtx R e) e

/-- The expression `e` of the variables of the input has a value of the type `T`, that the classes
of the codes speak of. -/
def sideTy [ByResults] (R : InputRead) (e : Expr) (T : Ty) : Bool :=
  sideVars R e && (!ByResults.on || sideSame R e) && hasVal e &&
    match tcE R.ctors R.sorts (instL (lamGt R e)) [] (sideCtx R e) e with
    | some U => Inox.Lowered.tyEq 100 (erase U) T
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
theorem sideVars_typed (hO : O.Sound) {R : InputRead} (hTW : O.TypingWF R.program)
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
    rcases h1 with ha | ⟨hf, hk⟩
    · exact (funPlain_of_has_type hO hTW ha ht).2
    · exact tcv_of_has_type_nil hO hTW (hasTyFieldsB_ok hf) hk ht
  · cases h1

/-- The bindings of a solution are of the types of `sideCtx`, and bind the free variables that it
has. -/
theorem sideCtx_ok (hO : O.Sound) {R : InputRead} (hTW : O.TypingWF R.program)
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
theorem sideCtx_same [ByResults] (hO : O.Sound) {R : InputRead} (hTW : O.TypingWF R.program)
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
  · exact (val_fo (P := R.program) (T := erase T0) h1 hv1).selfT
  · obtain ⟨w, hw, ht⟩ := inTys_typed h hbs hT0
    rw [hl] at hw; cases hw
    have he : erase T0 = T0 := toldTy_erase (P := R.program) h1
    rw [he]
    exact ((hR _ h1 _ _).1 ht).selfT

/-- An expression of `sideTy` has a value, of the type, in every solution of the input. -/
theorem side_value [ByResults] (hO : O.Sound) {R : InputRead} (hTW : O.TypingWF R.program)
    {vs : List Value} (h : InputSolution O R vs) {bs : List Binding}
    (hbs : bind_all (R.vars.map Prod.fst) vs = .Ok bs) {e : Expr} {T : Ty}
    (hR : ByResults.on → ResultsOk O R.program) (he : sideTy R e T = true) :
    ∃ v, (∀ n, feval noGraph O R.program n (.Env [] bs) e = .Ok v) ∧ CVal O R.program T v := by
  simp only [sideTy, Bool.and_eq_true] at he
  obtain ⟨⟨⟨hv, hon⟩, hval⟩, ht⟩ := he
  split at ht
  rotate_left
  · cases ht
  next U hU =>
  rw [← Inox.Lowered.tyEq_eq _ _ _ ht]
  obtain ⟨v, hev⟩ : ∃ v, ∀ n, feval noGraph O R.program n (.Env [] bs) e = .Ok v := by
    cases e <;> simp only [hasVal, Bool.false_eq_true] at hval
    case Variable x =>
      obtain ⟨-, v, -, hl, -⟩ := sideVars_typed hO hTW h hbs hv (x := x) (by simp [fvE])
      exact ⟨v, fun n => by simp [fevalA, env_vars, hl]⟩
    case Lambda ps b => exact ⟨_, fun n => by simp only [fevalA]; rfl⟩
  obtain ⟨hV, hB⟩ := sideCtx_ok hO hTW h hbs hv
  have hGT := gtOk_of_instances_ok (lamGt_ok R e)
  have h0 := Inox.Truth.feval_sound_guarded hO hTW (hev 0)
  refine ⟨v, hev, eval_with_tcv (qa := O.answer) hO hGT hU hV hB
    tyAgree_nil (n := 0) (tys := []) (by rw [eval_with_answer]; exact h0), fun on => ?_⟩
  -- where the classes go by results, it is of one class with itself
  have hs : sideSame R e = true := by simpa [on] using hon
  have hB' : CtxBound (sideCtx R e) bs (.Lambda [] e) := fun x hx =>
    hB x (by simpa [occurs_free, occurs_free_params, mem_id, param_ids] using hx)
  have hE := sideCtx_same hO hTW (hR on).told h hbs hv hs
  simp only [sideSame, Bool.and_eq_true] at hs
  replace hs := (⟨hs.1, (sameB_defs _ _).trans hs.2⟩ : _ ∧ sameB R.program _ _ _ = true)
  obtain ⟨_, _, _, hc⟩ := (evalSame_of_check on hO hTW ((hR on).adm _) hGT hU hs.2).nil hGT hU
    hB' hB' hE h0
  exact (csame_val hc).1.2 on

/-- `Sh`, as a check. -/
def shB (P : Program) (T : Ty) : Bool := shTy (pSs P) (shSorts (pCs P) (pSs P)) true (fun _ => true) T

/-- The variables of `e` of function values that the input types as such, with the types of their
parameters: where functions are total, they have values at every argument. -/
def sideFuns (R : InputRead) (e : Expr) : List (Id × List Ty) :=
  (fvE e).filterMap fun x => match (inTys R).lookup x with
    | some (.FunctionType Ts _) => if Ts.all (shB R.program) then some (x, Ts) else none
    | _ => none

/-- The function value of `e`, of `sideTy` at `FunctionType Ts U`, has a value at every argument,
where functions are total and the classes don't go by results: `e` is a variable of the type, or a lambda whose body always has a value
(`valued`). -/
def sideTotal (R : InputRead) (e : Expr) (Ts : List Ty) (U : Ty) : Bool :=
  match e with
  | .Variable x => match (inTys R).lookup x with
    | some T => Inox.Lowered.tyEq 100 T (.FunctionType Ts U)
    | none => false
  | .Lambda ps b => (param_ids ps).length == Ts.length &&
      valued R.funs R.ctors R.sorts (instL (lamGt R e)) noRich 1000 false []
        ((sideFuns R e).filter fun p => !mem_id p.1 (param_ids ps))
        ((param_ids ps).zip Ts ++ sideCtx R e) b
  | _ => false

/-- A variable that the input types as a function value has a value at every argument of the types
of its parameters, where functions are total. -/
theorem inTys_total (hO : O.Sound) {R : InputRead} (hTW : O.TypingWF R.program)
    (htot : R.total = true) {vs : List Value} (h : InputSolution O R vs) {bs : List Binding}
    (hbs : bind_all (R.vars.map Prod.fst) vs = .Ok bs) {x : Id} {Ts : List Ty} {U : Ty}
    (hx : (inTys R).lookup x = some (.FunctionType Ts U)) (hTs : ∀ T ∈ Ts, Sh R.program T)
    {w : Value} (hw : lookup_var bs x = .Ok w) {ys : List Value} (hys : TCVL O R.program Ts ys) :
    ∃ a, Has O R.program w ys a := by
  obtain ⟨w', hw', ht⟩ := inTys_typed h hbs hx
  rw [hw] at hw'; cases hw'
  have hP : R.program = .Program R.funs R.ctors R.sorts R.interps
      (if R.extEq then .ExtensionalEquality else .NoFunctionEquality) .TotalFunctions := by
    simp [InputRead.program, htot]
  have hh := (have_types_told hO hTW (fun T h => by simp [Told, toldTy, hTs T h]) bs ys).2 hys
  rw [hP] at ht hh hTW ⊢
  exact has_of_total hO hTW ht hh

/-- Where the classes go by results, a function value that they speak of has a value at every such
argument, where functions are total. -/
theorem val_total [ByResults] (on : ByResults.on) {P : Program} (htot : TotalFns P) {Ts : List Ty}
    {U : Ty} {v : Value} (hv : CVal O P (.FunctionType Ts U) v) {ys : List Value} (hy : CVals O P Ts ys) :
    ∃ a, Has O P v ys a := by
  have h := perT_fn (hv.2 on)
  obtain ⟨n, r, hr⟩ := (h.2.2 ys ys (hy.2 on)).1 htot
  exact ⟨r, n, hr⟩

/-- A function value of `sideTotal` has a value at arguments of the types of its parameters, where
functions are total. -/
theorem side_total (hO : O.Sound) {R : InputRead} (hTW : O.TypingWF R.program)
    (htot : R.total = true)
    {vs : List Value} (h : InputSolution O R vs) {bs : List Binding}
    (hbs : bind_all (R.vars.map Prod.fst) vs = .Ok bs) {e : Expr} {Ts : List Ty} {U : Ty}
    (hs : sideVars R e = true) (he : sideTotal R e Ts U = true) {v : Value}
    {m : Int}
    (hev : feval noGraph O R.program m (.Env [] bs) e = .Ok v) (hTs : ∀ T ∈ Ts, Sh R.program T)
    {ys : List Value} (hyt : TCVL O R.program Ts ys) :
    ∃ a, Has O R.program v ys a := by
  unfold sideTotal at he
  split at he
  · next x =>
    split at he
    · next T hT =>
      rw [Inox.Lowered.tyEq_eq _ _ _ he] at hT
      simp only [fevalA, env_vars] at hev
      exact inTys_total hO hTW htot h hbs hT hTs hev hyt
    · cases he
  · next ps b =>
    simp only [Bool.and_eq_true, beq_iff_eq] at he
    obtain ⟨hl, hk⟩ := he
    obtain ⟨cs, hcs⟩ := Inox.Lowered.bind_all_ok' (hl.trans (tcvl_length hyt))
    obtain ⟨hV, hB⟩ := sideCtx_ok hO hTW h hbs hs
    have hF : FunsV O R.program (sideFuns R (.Lambda ps b))
        (sort_bindings (trim_vars (.Lambda ps b) [] bs)) := by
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
      exact inTys_total hO hTW htot h hbs hT (List.all_eq_true.mp hsh) (lookup_trim_ok hw).2 hx
    simp only [fevalA, Result.Ok.injEq] at hev
    subst hev
    obtain ⟨a, ⟨k, hk⟩, -⟩ := valued_sound (evalOk_of_sound hO) (gtOk_of_instances_ok (lamGt_ok R (.Lambda ps b)))
      rich_none _ _ tyAgree_nil _ _ b (append_env cs (sort_bindings (trim_vars (.Lambda ps b) [] bs))) hk
      (ctxV_bind (ctxV_trim hV _) (by rwa [erase_all_id fun T hT => sh_erase (hTs T hT)]) hcs)
      (CtxBound.bind hl hcs fun x h1 h2 => hB.trim x (by simp [occurs_free, h1, h2]))
      (funsV_bind hF hcs (q := fun f => !mem_id f (param_ids ps)) fun f hf hm => by
        simp [Inox.Canon.mem_id_iff.mpr hm] at hf) (fun h => by cases h)
    refine ⟨a, max k 0 + 1, ?_⟩
    have hn : ¬ (max k 0 + 1 ≤ 0) := by omega
    simp only [apply, capture, hn, hcs, ↓reduceDIte, add_sub_cancel_right]
    exact eval_up (evalOk_of_sound hO) (le_max_left _ _) hk
  · cases he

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

theorem sideTy_vars [ByResults] {R : InputRead} {e : Expr} {T : Ty} (h : sideTy R e T = true) :
    sideVars R e = true := by
  simp only [sideTy, Bool.and_eq_true] at h
  exact h.1.1.1

end Inox.Joined
