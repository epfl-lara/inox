/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.TypedTerms.Build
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
# The components of the tuples that terms hold

A variable of a context has a value of its type (`ctx_find`), and so do the components of this value
at any depth: those of tuples and of dependent tuples, also through refinements and type parameters
(`selTy`, `selTy_ok`). So the selections of components that are integers or Booleans have values of
these kinds (`selK_ok`).
-/

namespace Inox.TypedTerms

open Inox.Bridge Inox.Semantics Inox.Lowered Logos
open Eo SmtEval Smtm

/-- The type of the component at `i`, from zero, of the values of a type of tuples, in `n` steps, with
the type environment in which it is read. -/
def compTy : Nat → List TypeBinding → Ty → Nat → Option (List TypeBinding × Ty)
  | _, tenv, .TupleType ts, i => ts[i]?.map (tenv, ·)
  | _, tenv, .SigmaType ps U, i => (param_types ps ++ [U])[i]?.map (tenv, ·)
  | n + 1, tenv, .RefinementType _ U _, i => compTy n tenv U i
  | n + 1, tenv, .TypeParameter x, i => match lookup_type tenv x with
    | some (.TypeBinding _ U uenv) => compTy n uenv U i
    | none => none
  | _, _, _, _ => none

/-- The type of the value of a variable of a context, or of a component of it at any depth, with the
type environment in which it is read. -/
def selTy (tenv : List TypeBinding) (ctx : List CVar) : Expr → Option (List TypeBinding × Ty)
  | .Variable x => (ctx.find? fun v => decide (v.x = x)).map fun v => (tenv, v.T)
  | .TupleSelect e i => if 1 ≤ i then
      (selTy tenv ctx e).bind fun (tenv', T) => compTy 32 tenv' T (i - 1).toNat
    else none
  | _ => none

/-- The kind of the values of `selTy`, where they are integers or Booleans. -/
def selK (tenv : List TypeBinding) (ctx : List CVar) (e : Expr) : Option SK :=
  (selTy tenv ctx e).bind fun (tenv', T) => tyK 32 tenv' T

set_option linter.unusedSectionVars false
variable [FunTyping] [FunCodes]

/-- A variable of a context has the value that its term holds. -/
theorem ctx_find {O : Oracle} {D : List Data} {P : Program} {K : CMap} {C : Codes} {CT : DCodes}
    {M : SmtModel} {tenv : List TypeBinding} {x : Id} {u : CVar} :
    ∀ {ctx : List CVar} {bs : List Binding},
      CtxOk D O P K C CT M tenv ctx bs → (ctx.find? fun v => decide (v.x = x)) = some u →
      ∃ bs' v w, lookup_var bs x = .Ok v ∧ HoldsAt D O P K C CT M (.Env tenv bs') u.t u.k u.T u.A v w
  | [], _, _, h => by cases h
  | _ :: _, [], h, _ => by simp [CtxOk] at h
  | c :: ctx, .Binding y v :: bs, ⟨hy, ⟨w, hw⟩, hr⟩, h => by
    subst hy
    rw [List.find?_cons] at h
    split at h
    · next hx =>
      cases h
      rw [decide_eq_true_eq] at hx
      exact ⟨bs, v, w, by simp [lookup_var, hx], hw⟩
    · next hx =>
      obtain ⟨bs', v', w', h1, h2⟩ := ctx_find hr h
      have hx : ¬ c.x = x := by simpa using hx
      exact ⟨bs', v', w', by simpa [lookup_var, hx, Ne.symm hx, eq_comm] using h1, h2⟩

theorem evs_var {O : Oracle} {P : Program} {E : Env} {x : Id} {v : Value}
    (h : lookup_var (env_vars E) x = .Ok v) (n : Int) : feval noGraph O P n E (.Variable x) = .Ok v := by
  show fevalA _ _ _ _ _ _ _ = _
  rw [fevalA, h]

theorem nth_getElem : ∀ {vs : List Value} {i : Int} {v : Value}, 1 ≤ i →
    vs[(i - 1).toNat]? = some v → nth vs i = .Ok v
  | [], _, _, _, h => by simp at h
  | w :: vs, i, v, hi, h => by
    rw [nth]
    by_cases h1 : i = 1
    · subst h1
      simpa using h
    · rw [dite_eq_right h1]
      refine nth_getElem (by omega) ?_
      rw [show (i - 1).toNat = (i - 1 - 1).toNat + 1 by omega, List.getElem?_cons_succ] at h
      exact h

section
variable {O : Oracle} (hO : O.Sound) {PW : Program} (hTW : O.TypingWF PW)

theorem sigma_get {P : Program} {tenv : List TypeBinding} {tb : Ty} : ∀ {ps : List Param}
    {bs : List Binding} {vs : List Value} {i : Nat} {T : Ty}, SigmaTyped O P (.Env tenv bs) vs ps tb →
      (param_types ps ++ [tb])[i]? = some T →
      ∃ u bs', vs[i]? = some u ∧ O.has_type P (.Env tenv bs') u T = true
  | [], bs, [v], i, T, h, hi => by
    cases i with
    | zero => cases hi; exact ⟨v, bs, rfl, h⟩
    | succ i => simp [param_types] at hi
  | [], _, [], _, _, h, _ => by simp [SigmaTyped] at h
  | [], _, _ :: _ :: _, _, _, h, _ => by simp [SigmaTyped] at h
  | .Param x t :: ps, _, [], _, _, h, _ => by simp [SigmaTyped] at h
  | .Param x t :: ps, bs, v :: vs, i, T, h, hi => by
    simp only [SigmaTyped] at h
    cases i with
    | zero => cases hi; exact ⟨v, bs, rfl, h.1⟩
    | succ i => exact sigma_get (vs := vs) (i := i) h.2 (by simpa [param_types] using hi)

include hO hTW

/-- The values of a type of tuples have components of the types of `compTy`. -/
theorem compTy_ok {P : Program} {v : Value} : ∀ {n : Nat} {tenv tenv' : List TypeBinding} {T T' : Ty}
    {i : Nat} {bs : List Binding}, compTy n tenv T i = some (tenv', T') →
      O.has_type P (.Env tenv bs) v T = true →
      ∃ vs u bs', v = .TupleV vs ∧ vs[i]? = some u ∧ O.has_type P (.Env tenv' bs') u T' = true := by
  have tup : ∀ {tenv tenv' : List TypeBinding} {ts : List Ty} {T' : Ty} {i : Nat} {bs : List Binding},
      ts[i]?.map (tenv, ·) = some (tenv', T') →
      O.has_type P (.Env tenv bs) v (.TupleType ts) = true →
      ∃ vs u bs', v = .TupleV vs ∧ vs[i]? = some u ∧ O.has_type P (.Env tenv' bs') u T' = true := by
    intro tenv tenv' ts T' i bs h hv
    obtain ⟨T0, hT, he⟩ := Option.map_eq_some_iff.mp h
    cases he
    obtain ⟨vs, rfl, hvs⟩ := (has_type_tuple hO hTW).mp hv
    obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp hT
    have hi' : i < vs.length := hvs.length_eq ▸ hi
    exact ⟨vs, vs[i], bs, rfl, List.getElem?_eq_getElem hi', hvs.get hi' hi⟩
  have sig : ∀ {tenv tenv' : List TypeBinding} {ps : List Param} {U T' : Ty} {i : Nat}
      {bs : List Binding}, (param_types ps ++ [U])[i]?.map (tenv, ·) = some (tenv', T') →
      O.has_type P (.Env tenv bs) v (.SigmaType ps U) = true →
      ∃ vs u bs', v = .TupleV vs ∧ vs[i]? = some u ∧ O.has_type P (.Env tenv' bs') u T' = true := by
    intro tenv tenv' ps U T' i bs h hv
    obtain ⟨T0, hT, he⟩ := Option.map_eq_some_iff.mp h
    cases he
    obtain ⟨vs, rfl, hvs⟩ := (has_type_sigma hO hTW).mp hv
    obtain ⟨u, bs', h1, h2⟩ := sigma_get hvs hT
    exact ⟨vs, u, bs', rfl, h1, h2⟩
  intro n
  induction n with
  | zero =>
    intro tenv tenv' T T' i bs h hv
    cases T <;> simp only [compTy, reduceCtorEq] at h
    · exact tup h hv
    · exact sig h hv
  | succ n ih =>
    intro tenv tenv' T T' i bs h hv
    cases T <;> simp only [compTy, reduceCtorEq] at h
    case TupleType => exact tup h hv
    case SigmaType => exact sig h hv
    case RefinementType => exact ih h ((has_type_ref hO hTW).mp hv).1
    case TypeParameter =>
      split at h
      · next hl => exact ih h ((has_type_tparam_bound hO hTW (env := .Env _ _) hl).mp hv)
      · cases h

/-- The expressions that `selTy` reads have values of its types, wherever the variables of the context
have their values. -/
theorem selTy_ok {D : List Data} {P : Program} {K : CMap} {C : Codes} {CT : DCodes} {M : SmtModel}
    {tenv : List TypeBinding} {ctx : List CVar} {bs : List Binding}
    (hc : CtxOk D O P K C CT M tenv ctx bs) {vars : List Binding}
    (hv : ∀ x ∈ ctx.map (·.x), lookup_var vars x = lookup_var bs x) :
    ∀ {e : Expr} {tenv' : List TypeBinding} {T : Ty}, selTy tenv ctx e = some (tenv', T) →
      ∃ v bs', (∀ n, feval noGraph O P n (.Env tenv vars) e = .Ok v) ∧
        O.has_type P (.Env tenv' bs') v T = true := by
  intro e
  induction e using selTy.induct with
  | case1 x =>
    intro tenv' T h
    obtain ⟨u, hu, he⟩ := Option.map_eq_some_iff.mp h
    cases he
    obtain ⟨bs', v, -, hl, -, -, ⟨hT, -⟩, -⟩ := ctx_find hc hu
    have hx : u.x = x := by simpa using List.find?_some hu
    exact ⟨v, bs', evs_var (E := .Env tenv vars) ((hv x (List.mem_map.mpr
      ⟨u, List.mem_of_find?_eq_some hu, hx⟩)).trans hl), hT⟩
  | case2 e i hi ih =>
    intro tenv' T h
    rw [selTy, ite_eq_left hi] at h
    obtain ⟨⟨tenv1, T1⟩, h1, h2⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨v, bs1, hv, hT⟩ := ih h1
    obtain ⟨vs, u, bs', rfl, hu, huT⟩ := compTy_ok hO hTW h2 hT
    refine ⟨u, bs', fun n => ?_, huT⟩
    have hv := hv n
    change fevalA _ _ _ _ _ _ _ = _ at hv
    show fevalA _ _ _ _ _ _ _ = _
    rw [fevalA, hv]
    exact nth_getElem hi hu
  | case3 e i hi =>
    intro tenv' T h
    rw [selTy, ite_eq_right hi] at h
    cases h
  | case4 e h1 h2 =>
    intro tenv' T h
    rw [selTy] at h
    · cases h
    all_goals assumption

/-- The expressions that `selK` reads have values of its kinds, wherever the variables of the context
have their values. -/
theorem selK_ok {D : List Data} {P : Program} {K : CMap} {C : Codes} {CT : DCodes} {M : SmtModel}
    {tenv : List TypeBinding} {ctx : List CVar} {bs : List Binding}
    (hc : CtxOk D O P K C CT M tenv ctx bs) (e : Expr) (k : SK) (vars : List Binding)
    (h : selK tenv ctx e = some k) (hv : ∀ x ∈ ctx.map (·.x), lookup_var vars x = lookup_var bs x) :
    ∃ v, Evs O P (.Env tenv vars) e v ∧ k.has v := by
  obtain ⟨⟨tenv', T⟩, h1, h2⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨v, bs', he, hT⟩ := selTy_ok hO hTW hc hv h1
  exact ⟨v, ⟨0, he 0⟩, tyK_has hO hTW h2 hT⟩

end

end Inox.TypedTerms
