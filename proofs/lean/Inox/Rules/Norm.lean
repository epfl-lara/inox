/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Reached.Check
public import Inox.Rules.Flat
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
# Terms with the definitions of the certificate in place

The solver names the values of the lets and of the arguments of a query, and the calls of the
certificate have these names where the bodies of the functions have the terms. `Paths.norm` puts
the definitions in the place of the names. `Inox/Rules/NormSound.lean` proves that this doesn't change what
the terms and the calls mean.
-/

namespace Inox.Rules

open Eo
open SmtEval
open Smtm
open Inox.Fresh
open Inox.Extend
open Inox.Bridge

/-- The sort of `t` is known, and isn't that of regular expressions. -/
def valueSortB (t : SmtTerm) : Bool :=
  !decide (__smtx_typeof t = SmtType.None) && !decide (__smtx_typeof t = SmtType.RegLan)

/-- `valueSortB`, which types the term once. -/
def valueSortBOnce (t : SmtTerm) : Bool :=
  match __smtx_typeof t with
  | .None | .RegLan => false
  | _ => true

@[csimp] theorem valueSortB_eq_once : @valueSortB = @valueSortBOnce := by
  funext t
  unfold valueSortB valueSortBOnce
  cases __smtx_typeof t <;> rfl

/-- The constants of the definitions `ds` that aren't Booleans, with their definitions. -/
def bindsOf (ds : List (SmtTerm × SmtTerm)) : List (native_String × SmtType × SmtTerm) :=
  ds.filterMap fun d => match d.1 with
    | .UConst s T => if decide (Unreserved s) && !decide (T = SmtType.Bool) && plainHead d.2 &&
        valueSortB d.2 then some (s, T, d.2) else none
    | _ => none

theorem bindsOf_append (ds es : List (SmtTerm × SmtTerm)) :
    bindsOf (ds ++ es) = bindsOf ds ++ bindsOf es := List.filterMap_append

/-- The constants that aren't Booleans, with their definitions. -/
def _root_.Inox.Bridge.Paths.binds (p : Paths) : List (native_String × SmtType × SmtTerm) :=
  bindsOf p.defs

/-- The term `t` with the definitions `σ` in place, up to `n` times over. -/
def normT (σ : List (native_String × SmtType × SmtTerm)) : Nat → SmtTerm → SmtTerm
  | 0, t => t
  | n + 1, t =>
    if noBinder t then
      let t' := substSmt σ t
      if t' = t then t else normT σ n t'
    else t

/-- The term `t` with the definitions of `p` in place, and its sums, products, conjunctions and
disjunctions grouped to the right. -/
def _root_.Inox.Bridge.Paths.norm (p : Paths) (t : SmtTerm) : SmtTerm := flatT (normT p.binds 8 t)

/-- What `bindsOf ds` gives the constant `s` of the sort `T`: only the definition of this one is typed. -/
def findBind (ds : List (SmtTerm × SmtTerm)) (s : native_String) (T : SmtType) : SmtTerm :=
  match ds.find? fun d => (match d.1 with
    | .UConst s' T' => s' == s && T' == T
    | _ => false) && (decide (Unreserved s) && !decide (T = SmtType.Bool) && plainHead d.2 && valueSortB d.2) with
  | some d => d.2
  | none => .UConst s T

theorem findBind_eq (s : native_String) (T : SmtType) : ∀ (ds : List (SmtTerm × SmtTerm)),
    findBind ds s T = substConst (bindsOf ds) s T
  | [] => rfl
  | d :: ds => by
    have ih := findBind_eq s T ds
    obtain ⟨a, b⟩ := d
    unfold findBind substConst at ih ⊢
    rw [List.find?_cons, bindsOf, List.filterMap_cons, ← bindsOf]
    cases a
    case UConst s' T' =>
      by_cases hc : (decide (Unreserved s') && !decide (T' = SmtType.Bool) && plainHead b &&
          valueSortB b) = true
      · by_cases he : (s' == s && T' == T) = true
        · obtain ⟨rfl, rfl⟩ : s' = s ∧ T' = T := by simpa using he
          simp [hc]
        · simp only [he, hc, ite_true, List.find?_cons, Bool.false_and]
          exact ih
      · by_cases he : (s' == s && T' == T) = true
        · obtain ⟨rfl, rfl⟩ : s' = s ∧ T' = T := by simpa using he
          simp only [hc, Bool.and_false]
          exact ih
        · simp only [he, hc, Bool.false_and]
          exact ih
    all_goals exact ih

/-- `substSmt`, where `f` gives the terms of the constants that `σ` binds. -/
def substSmtL (f : native_String → SmtType → SmtTerm) (σ : Thunk (List (native_String × SmtType × SmtTerm))) :
    SmtTerm → SmtTerm
  | .UConst s T => f s T
  | .Boolean b => .Boolean b
  | .Numeral n => .Numeral n
  | .DtCons s d i => .DtCons s d i
  | .DtSel s d i j => .DtSel s d i j
  | .DtTester s d i => .DtTester s d i
  | .not a => .not (substSmtL f σ a)
  | .Apply a b => .Apply (substSmtL f σ a) (substSmtL f σ b)
  | .or a b => .or (substSmtL f σ a) (substSmtL f σ b)
  | .and a b => .and (substSmtL f σ a) (substSmtL f σ b)
  | .imp a b => .imp (substSmtL f σ a) (substSmtL f σ b)
  | .eq a b => .eq (substSmtL f σ a) (substSmtL f σ b)
  | .plus a b => .plus (substSmtL f σ a) (substSmtL f σ b)
  | .neg a b => .neg (substSmtL f σ a) (substSmtL f σ b)
  | .mult a b => .mult (substSmtL f σ a) (substSmtL f σ b)
  | .lt a b => .lt (substSmtL f σ a) (substSmtL f σ b)
  | .leq a b => .leq (substSmtL f σ a) (substSmtL f σ b)
  | .gt a b => .gt (substSmtL f σ a) (substSmtL f σ b)
  | .geq a b => .geq (substSmtL f σ a) (substSmtL f σ b)
  | .div a b => .div (substSmtL f σ a) (substSmtL f σ b)
  | .mod a b => .mod (substSmtL f σ a) (substSmtL f σ b)
  | .select a b => .select (substSmtL f σ a) (substSmtL f σ b)
  | .set_union a b => .set_union (substSmtL f σ a) (substSmtL f σ b)
  | .set_inter a b => .set_inter (substSmtL f σ a) (substSmtL f σ b)
  | .set_minus a b => .set_minus (substSmtL f σ a) (substSmtL f σ b)
  | .set_member a b => .set_member (substSmtL f σ a) (substSmtL f σ b)
  | .set_subset a b => .set_subset (substSmtL f σ a) (substSmtL f σ b)
  | .ite c a b => .ite (substSmtL f σ c) (substSmtL f σ a) (substSmtL f σ b)
  | t => substSmt σ.get t

theorem substSmtL_eq {f : native_String → SmtType → SmtTerm}
    {σ : Thunk (List (native_String × SmtType × SmtTerm))}
    (h : ∀ s T, f s T = substConst σ.get s T) (t : SmtTerm) : substSmtL f σ t = substSmt σ.get t := by
  fun_induction substSmtL f σ t <;> simp only [substSmt, *]

/-- `normT`, where `f` gives the terms of the constants that `σ` binds. -/
def normTL (f : native_String → SmtType → SmtTerm) (σ : Thunk (List (native_String × SmtType × SmtTerm))) :
    Nat → SmtTerm → SmtTerm
  | 0, t => t
  | n + 1, t =>
    if noBinder t then
      let t' := substSmtL f σ t
      if t' = t then t else normTL f σ n t'
    else t

theorem normTL_eq {f : native_String → SmtType → SmtTerm} {σ : Thunk (List (native_String × SmtType × SmtTerm))}
    (h : ∀ s T, f s T = substConst σ.get s T) : ∀ (n : Nat) (t : SmtTerm), normTL f σ n t = normT σ.get n t
  | 0, _ => rfl
  | n + 1, t => by simp only [normTL, normT, substSmtL_eq h, normTL_eq h n]

/-- The terms that constants are bound to, each found out when it is first asked for. -/
abbrev BindTab := @Std.HashMap SmtTerm (Thunk SmtTerm) smtBEq _

/-- The term of the constant `s` of the sort `T` in `m`. -/
def BindTab.find (m : BindTab) (s : native_String) (T : SmtType) : SmtTerm :=
  match m[SmtTerm.UConst s T]? with
  | some t => t.get
  | none => .UConst s T

/-- The terms that `findBind ds` gives. -/
def bindTab : List (SmtTerm × SmtTerm) → BindTab
  | [] => ∅
  | d :: ds =>
    let m := bindTab ds
    match d.1 with
    | .UConst s T =>
      let u := m[SmtTerm.UConst s T]?
      m.insert (.UConst s T) (Thunk.mk fun _ =>
        if decide (Unreserved s) && !decide (T = SmtType.Bool) && plainHead d.2 && valueSortB d.2 then d.2 else
          match u with
          | some t => t.get
          | none => .UConst s T)
    | _ => m

theorem bindTab_find (s : native_String) (T : SmtType) : ∀ (ds : List (SmtTerm × SmtTerm)),
    (bindTab ds).find s T = findBind ds s T
  | [] => by simp [bindTab, BindTab.find, findBind]
  | (a, b) :: ds => by
    have ih := bindTab_find s T ds
    unfold bindTab
    cases a
    case UConst s' T' =>
      unfold BindTab.find at ih ⊢
      dsimp only
      rw [@Std.HashMap.getElem?_insert _ _ smtBEq _ _ (@instEquivBEqOfLawfulBEq _ smtBEq smtBEq_lawful)
        (@instLawfulHashableOfLawfulBEq _ smtBEq _ smtBEq_lawful)]
      by_cases he : s' = s ∧ T' = T
      · obtain ⟨rfl, rfl⟩ := he
        rw [ite_eq_left ((smtBEq_iff _ _).mpr rfl)]
        by_cases hc : (decide (Unreserved s') && !decide (T' = SmtType.Bool) && plainHead b && valueSortB b) = true
        · simp [Thunk.get, findBind, hc]
        · simp only [Thunk.get, hc]
          refine ih.trans ?_
          simp only [findBind, List.find?_cons, hc, Bool.and_false]
      · rw [ite_eq_right fun h => he (by simpa using (smtBEq_iff _ _).mp h)]
        have hb : (s' == s && T' == T) = false := Bool.eq_false_iff.mpr fun h => he (by simpa using h)
        refine ih.trans ?_
        simp only [findBind, List.find?_cons, hb, Bool.false_and]
    all_goals
      refine ih.trans ?_
      simp only [findBind, List.find?_cons, Bool.false_and]

/-- `Paths.norm`, which types only the definitions of the constants of the term. -/
def normOnce (p : Paths) (t : SmtTerm) : SmtTerm :=
  flatT (normTL (bindTab p.defs).find (Thunk.mk fun _ => p.binds) 8 t)

@[csimp] theorem norm_eq_once : @Inox.Bridge.Paths.norm = @normOnce := by
  funext p t
  exact (congrArg flatT (normTL_eq (σ := Thunk.mk fun _ => p.binds)
    (fun s T => (bindTab_find s T p.defs).trans (findBind_eq s T p.defs)) 8 t)).symm

/-- The terms `ts` with the definitions of `p` in place (`Paths.norm`). -/
def _root_.Inox.Bridge.Paths.normAll (p : Paths) (ts : List SmtTerm) : List SmtTerm := ts.map p.norm

/-- `Paths.normAll`, which makes the table of the definitions once. -/
def normAllOnce (p : Paths) (ts : List SmtTerm) : List SmtTerm :=
  let m := bindTab p.defs
  let σ := Thunk.mk fun _ => p.binds
  ts.map fun t => flatT (normTL m.find σ 8 t)

@[csimp] theorem normAll_eq_once : @Inox.Bridge.Paths.normAll = @normAllOnce := by
  funext p ts
  refine List.map_congr_left fun t _ => ?_
  exact (congrArg flatT (normTL_eq (σ := Thunk.mk fun _ => p.binds)
    (fun s T => (bindTab_find s T p.defs).trans (findBind_eq s T p.defs)) 8 t)).symm

/-- The terms `t` and `u` are the same with the definitions of `p` in place, or once they are reduced
under `K` too: Inox leaves out of a body the operands that the values of captured variables or of
arguments decide, such as `true` in a conjunction. -/
def _root_.Inox.Bridge.Paths.same (p : Paths) (K : List (SmtTerm × Bool)) (t u : SmtTerm) : Bool :=
  let t' := p.norm t
  let u' := p.norm u
  decide (t' = u') || decide (red K t' = red K u')

/-- The call `c` with the definitions of `p` in place in its arguments. -/
def _root_.Inox.Bridge.Paths.normCall (p : Paths) (c : SmtTerm) : SmtTerm :=
  spine (smtHead c) ((smtArgs c).map p.norm)

/-- The literals `K`, also with the definitions of constants in place, where that changes them. -/
def _root_.Inox.Bridge.Paths.withNorm (p : Paths) (K : List (SmtTerm × Bool)) : List (SmtTerm × Bool) :=
  K ++ (K.map fun k => (p.norm k.1, k.2)).filter fun k => !K.contains k

/-! ## The arguments of calls -/

private theorem spine_append : ∀ (f : SmtTerm) (xs ys : List SmtTerm),
    spine f (xs ++ ys) = spine (spine f xs) ys
  | _, [], _ => rfl
  | f, x :: xs, ys => spine_append (.Apply f x) xs ys

/-- The number of arguments of the application `t`. -/
def applyDepth : SmtTerm → Nat
  | .Apply f _ => applyDepth f + 1
  | _ => 0

theorem spine_smtHead_smtArgs (c : SmtTerm) : spine (smtHead c) (smtArgs c) = c := by
  have haux : ∀ n t, applyDepth t ≤ n → spine (smtHead t) (smtArgs t) = t := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro t hle
      unfold smtHead
      split
      · next f a =>
        have hlt : applyDepth f < n := by change applyDepth f + 1 ≤ n at hle; omega
        change spine (smtHead f) (smtArgs f ++ [a]) = .Apply f a
        rw [spine_append, ih (applyDepth f) hlt f (Nat.le_refl _)]; rfl
      · next t' hne =>
        unfold smtArgs
        split
        · next f a => exact absurd rfl (hne f a)
        · rfl
  exact haux (applyDepth c) c (Nat.le_refl _)

end Inox.Rules
