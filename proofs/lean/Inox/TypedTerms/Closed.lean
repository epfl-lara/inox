/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Fresh
public import Inox.Unfold
public import Inox.Terms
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
# The values of closed terms

The steps evaluate the calls of functions at literals: they state `f 3 = 9` where the program has
`f x = x * x`, whose instance is `f 3 = 3 * 3`. A term of literals and operations has the same value
in every model, which is that of a literal (`closedVal_eval`), so that the clauses that hold in a
model do with the literals in the place of such terms (`closedClauses_hold`).
-/

namespace Inox.TypedTerms

open Eo SmtEval Smtm Inox.Fresh

/-- The value of an operation of integers. -/
def onInts (f : Int → Int → SmtValue) : Option SmtValue → Option SmtValue → Option SmtValue
  | some (.Numeral x), some (.Numeral y) => some (f x y)
  | _, _ => none

/-- The value of an operation of Booleans. -/
def onBools (f : Bool → Bool → SmtValue) : Option SmtValue → Option SmtValue → Option SmtValue
  | some (.Boolean x), some (.Boolean y) => some (f x y)
  | _, _ => none

/-- The value of an operation of bit-vectors. -/
def onBVs (f : SmtValue → SmtValue → SmtValue) :
    Option SmtValue → Option SmtValue → Option SmtValue
  | some (.Binary n x), some (.Binary m y) => some (f (.Binary n x) (.Binary m y))
  | _, _ => none

theorem onInts_eq {f : Int → Int → SmtValue} {a b : Option SmtValue} {v : SmtValue}
    (h : onInts f a b = some v) :
    ∃ x y, a = some (.Numeral x) ∧ b = some (.Numeral y) ∧ v = f x y := by
  unfold onInts at h
  split at h
  · cases h; exact ⟨_, _, rfl, rfl, rfl⟩
  · cases h

theorem onBools_eq {f : Bool → Bool → SmtValue} {a b : Option SmtValue} {v : SmtValue}
    (h : onBools f a b = some v) :
    ∃ x y, a = some (.Boolean x) ∧ b = some (.Boolean y) ∧ v = f x y := by
  unfold onBools at h
  split at h
  · cases h; exact ⟨_, _, rfl, rfl, rfl⟩
  · cases h

theorem onBVs_eq {f : SmtValue → SmtValue → SmtValue} {a b : Option SmtValue} {v : SmtValue}
    (h : onBVs f a b = some v) : ∃ x y, a = some x ∧ b = some y ∧ v = f x y := by
  unfold onBVs at h
  split at h
  · cases h; exact ⟨_, _, rfl, rfl, rfl⟩
  · cases h

/-- The value of a term of literals and operations, which every model gives it: none for the others,
for the divisions by zero, whose values the models choose, and for the operations that Logos defines
without computing them. -/
def closedVal : SmtTerm → Option SmtValue
  | .Numeral i => some (.Numeral i)
  | .Boolean b => some (.Boolean b)
  | .Binary w n => some (.Binary w n)
  | .plus a b => onInts (fun x y => .Numeral (native_zplus x y)) (closedVal a) (closedVal b)
  | .neg a b =>
    onInts (fun x y => .Numeral (native_zplus x (native_zneg y))) (closedVal a) (closedVal b)
  | .mult a b => onInts (fun x y => .Numeral (native_zmult x y)) (closedVal a) (closedVal b)
  | .uneg a => match closedVal a with
    | some (.Numeral x) => some (.Numeral (native_zneg x))
    | _ => none
  | .abs a => match closedVal a with
    | some (.Numeral x) => some (.Numeral (native_zabs x))
    | _ => none
  | .div_total a b =>
    onInts (fun x y => .Numeral (native_div_total x y)) (closedVal a) (closedVal b)
  | .mod_total a b =>
    onInts (fun x y => .Numeral (native_mod_total x y)) (closedVal a) (closedVal b)
  | .div a b => match closedVal a, closedVal b with
    | some (.Numeral x), some (.Numeral y) =>
      if y = 0 then none else some (.Numeral (native_div_total x y))
    | _, _ => none
  | .mod a b => match closedVal a, closedVal b with
    | some (.Numeral x), some (.Numeral y) =>
      if y = 0 then none else some (.Numeral (native_mod_total x y))
    | _, _ => none
  | .lt a b => onInts (fun x y => .Boolean (native_zlt x y)) (closedVal a) (closedVal b)
  | .leq a b => onInts (fun x y => .Boolean (native_zleq x y)) (closedVal a) (closedVal b)
  | .gt a b => onInts (fun x y => .Boolean (native_zlt y x)) (closedVal a) (closedVal b)
  | .geq a b => onInts (fun x y => .Boolean (native_zleq y x)) (closedVal a) (closedVal b)
  | .not a => match closedVal a with
    | some (.Boolean x) => some (.Boolean (native_not x))
    | _ => none
  | .and a b => onBools (fun x y => .Boolean (native_and x y)) (closedVal a) (closedVal b)
  | .or a b => onBools (fun x y => .Boolean (native_or x y)) (closedVal a) (closedVal b)
  | .imp a b => onBools (fun x y => .Boolean (native_or (native_not x) y)) (closedVal a) (closedVal b)
  | .ite c a b => match closedVal c with
    | some (.Boolean true) => closedVal a
    | some (.Boolean false) => closedVal b
    | _ => none
  | .eq a b => match closedVal a, closedVal b with
    | some (.Numeral x), some (.Numeral y) => some (.Boolean (decide (x = y)))
    | some (.Boolean x), some (.Boolean y) => some (.Boolean (decide (x = y)))
    | some (.Binary n x), some (.Binary m y) => some (.Boolean (decide (n = m ∧ x = y)))
    | _, _ => none
  | .bvneg a => match closedVal a with
    | some (.Binary n x) => some (__smtx_model_eval_bvneg (.Binary n x))
    | _ => none
  | .bvnot a => match closedVal a with
    | some (.Binary n x) => some (__smtx_model_eval_bvnot (.Binary n x))
    | _ => none
  | .bvadd a b => onBVs __smtx_model_eval_bvadd (closedVal a) (closedVal b)
  | .bvsub a b => onBVs __smtx_model_eval_bvsub (closedVal a) (closedVal b)
  | .bvmul a b => onBVs __smtx_model_eval_bvmul (closedVal a) (closedVal b)
  | .bvand a b => onBVs __smtx_model_eval_bvand (closedVal a) (closedVal b)
  | .bvor a b => onBVs __smtx_model_eval_bvor (closedVal a) (closedVal b)
  | .bvxor a b => onBVs __smtx_model_eval_bvxor (closedVal a) (closedVal b)
  | .bvudiv a b => onBVs __smtx_model_eval_bvudiv (closedVal a) (closedVal b)
  | .bvurem a b => onBVs __smtx_model_eval_bvurem (closedVal a) (closedVal b)
  | .bvshl a b => onBVs __smtx_model_eval_bvshl (closedVal a) (closedVal b)
  | .bvlshr a b => onBVs __smtx_model_eval_bvlshr (closedVal a) (closedVal b)
  | .bvult a b => onBVs __smtx_model_eval_bvult (closedVal a) (closedVal b)
  | .bvugt a b => onBVs __smtx_model_eval_bvugt (closedVal a) (closedVal b)
  | _ => none

/-- The value that `closedVal` gives is the value of the term in every model. -/
theorem closedVal_eval (M : SmtModel) (t : SmtTerm) {v : SmtValue} (h : closedVal t = some v) :
    __smtx_model_eval M t = v := by
  fun_induction closedVal t generalizing v
  all_goals first
    | (cases h; done)
    | (cases h; rfl)
    | (rename_i iha ihb
       obtain ⟨x, y, hx, hy, rfl⟩ := onInts_eq h
       simp only [__smtx_model_eval, iha hx, ihb hy]
       rfl)
    | (rename_i iha ihb
       obtain ⟨x, y, hx, hy, rfl⟩ := onBools_eq h
       simp only [__smtx_model_eval, iha hx, ihb hy]
       rfl)
    | (rename_i iha ihb
       obtain ⟨x, y, hx, hy, rfl⟩ := onBVs_eq h
       simp only [__smtx_model_eval, iha hx, ihb hy])
    | (rename_i hc ihc iha
       simp only [__smtx_model_eval, ihc hc, iha h]
       rfl)
    | (rename_i hx iha
       cases h
       simp only [__smtx_model_eval, iha hx]
       first | done | rfl)
    | (rename_i hy hx iha ihb
       cases h
       simp only [__smtx_model_eval, iha hx, ihb hy, __smtx_model_eval_eq, native_veq,
         SmtValue.Numeral.injEq, SmtValue.Boolean.injEq, SmtValue.Binary.injEq])
    | (rename_i hy hx h0 iha ihb
       cases h
       simp [__smtx_model_eval, iha hx, ihb hy, __smtx_model_eval_eq, native_veq, h0,
         __smtx_model_eval_ite, __smtx_model_eval_div_total, __smtx_model_eval_mod_total])

/-- The literal of the value `v`, if it has one. -/
def litOf : SmtValue → Option SmtTerm
  | .Numeral i => some (.Numeral i)
  | .Boolean b => some (.Boolean b)
  | .Binary w n => some (.Binary w n)
  | _ => none

theorem litOf_eval (M : SmtModel) {v : SmtValue} {l : SmtTerm} (h : litOf v = some l) :
    __smtx_model_eval M l = v := by
  unfold litOf at h
  split at h <;> cases h <;> rfl

/-- The literal of the value of `t`, if it is a closed term that has one, and `t` otherwise. -/
def toLit (t : SmtTerm) : SmtTerm := ((closedVal t).bind litOf).getD t

theorem toLit_eval (M : SmtModel) (t : SmtTerm) :
    __smtx_model_eval M (toLit t) = __smtx_model_eval M t := by
  unfold toLit
  cases h : (closedVal t).bind litOf with
  | none => rfl
  | some l =>
    obtain ⟨v, hv, hl⟩ := Option.bind_eq_some_iff.mp h
    rw [Option.getD_some, litOf_eval M hl, closedVal_eval M t hv]

/-- `t` with the closed terms in it as the literals of their values, below the connectives, the
operations of integers and the applications. -/
def foldClosed : SmtTerm → SmtTerm
  | .eq a b => .eq (foldClosed a) (foldClosed b)
  | .imp a b => .imp (foldClosed a) (foldClosed b)
  | .or a b => .or (foldClosed a) (foldClosed b)
  | .and a b => .and (foldClosed a) (foldClosed b)
  | .not a => .not (foldClosed a)
  | .ite a b c => .ite (foldClosed a) (foldClosed b) (foldClosed c)
  | .lt a b => .lt (foldClosed a) (foldClosed b)
  | .leq a b => .leq (foldClosed a) (foldClosed b)
  | .gt a b => .gt (foldClosed a) (foldClosed b)
  | .geq a b => .geq (foldClosed a) (foldClosed b)
  | .plus a b => toLit (.plus (foldClosed a) (foldClosed b))
  | .neg a b => toLit (.neg (foldClosed a) (foldClosed b))
  | .mult a b => toLit (.mult (foldClosed a) (foldClosed b))
  | .uneg a => toLit (.uneg (foldClosed a))
  | .Apply f a =>
    let g := foldClosed f
    if plainHead f && plainHead g then .Apply g (foldClosed a) else .Apply f a
  | t => toLit t

theorem foldClosed_eval (M : SmtModel) (t : SmtTerm) :
    __smtx_model_eval M (foldClosed t) = __smtx_model_eval M t := by
  fun_induction foldClosed t
  all_goals first
    | exact toLit_eval M _
    | (rw [toLit_eval]; simp only [__smtx_model_eval, *])
    | (simp only [__smtx_model_eval, *])
    | (rename_i h iha ihb
       simp only [Bool.and_eq_true] at h
       rw [eval_apply_plain M h.1, eval_apply_plain M h.2]
       rw [ihb]
       exact congrArg (__smtx_model_eval_apply M · _) iha)

/-- The clauses of `ts` with closed terms, with the literals of their values in their place. -/
def closedClauses (ts : List SmtTerm) : List SmtTerm :=
  ts.filterMap fun t => let t' := foldClosed t; if t' = t then none else some t'

/-- The clauses of `closedClauses` hold where those that it reads do. -/
theorem closedClauses_hold {M : SmtModel} {ts : List SmtTerm}
    (h : ∀ c ∈ ts, __smtx_model_eval M c = .Boolean true) :
    ∀ c ∈ closedClauses ts, __smtx_model_eval M c = .Boolean true := by
  intro c hc
  obtain ⟨t, ht, hc⟩ := List.mem_filterMap.mp hc
  dsimp only at hc
  split at hc
  · cases hc
  · cases hc
    rw [foldClosed_eval, h t ht]

end Inox.TypedTerms
