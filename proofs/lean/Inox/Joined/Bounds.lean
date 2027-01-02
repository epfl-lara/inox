/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Bridge.Binders
public import Inox.Extend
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
# Comparisons of an integer with numerals

A recursive function that counts down ends since its calls are at smaller integers where the parameter is positive. That
it is follows from tests such as `n > 1`, or `n != 0` where the function requires `n >= 0`. `boundClauses` says how the
comparisons of a term with numerals among others follow from each other, for the entailment, which doesn't read them.
-/

namespace Inox.Joined

open Eo SmtEval Smtm Inox.Fresh Inox.Extend

/-- The comparison of `x` with a numeral that `t` is: that `x` is at least the integer, or that it isn't. -/
def boundOf (x : SmtTerm) : SmtTerm → Option (Bool × Int)
  | .leq a b => match a, b with
    | a, .Numeral d => if a = x then some (false, d + 1) else none
    | .Numeral d, b => if b = x then some (true, d) else none
    | _, _ => none
  | .lt a b => match a, b with
    | a, .Numeral d => if a = x then some (false, d) else none
    | .Numeral d, b => if b = x then some (true, d + 1) else none
    | _, _ => none
  | .geq a b => match a, b with
    | a, .Numeral d => if a = x then some (true, d) else none
    | .Numeral d, b => if b = x then some (false, d + 1) else none
    | _, _ => none
  | .gt a b => match a, b with
    | a, .Numeral d => if a = x then some (true, d + 1) else none
    | .Numeral d, b => if b = x then some (false, d) else none
    | _, _ => none
  | _ => none

/-- The integer that `t` equates `x` with. -/
def equalTo (x : SmtTerm) : SmtTerm → Option Int
  | .eq a b => match a, b with
    | a, .Numeral d => if a = x then some d else none
    | .Numeral d, b => if b = x then some d else none
    | _, _ => none
  | _ => none

/-- The comparison `t`, or its negation where `b` is false. -/
def boundLit (b : Bool) (t : SmtTerm) : SmtTerm := if b then t else .not t

/-- What the comparisons of the integer `x` with numerals among `ts` say of each other: a larger lower bound gives a
smaller one, an equality gives the bounds on both sides of the integer, and a lower bound that `x` isn't equal to
gives the next one. -/
def boundClauses (x : SmtTerm) (ts : List SmtTerm) : List SmtTerm :=
  if __smtx_typeof x = .Int then
    let bs := ts.filterMap fun t => (boundOf x t).map (t, ·)
    let es := ts.filterMap fun t => (equalTo x t).map (t, ·)
    (bs.flatMap fun (t, b, d) => bs.filterMap fun (t', b', d') =>
      if d' ≤ d ∧ t ≠ t' then some (.or (boundLit (!b) t) (boundLit b' t')) else none) ++
    es.flatMap fun (e, d) => bs.flatMap fun (t, b, d') =>
      .or (.not e) (boundLit (if d' ≤ d then b else !b) t) ::
        if d' = d then bs.filterMap fun (t', b', d'') =>
          if d'' = d + 1 then some (.or e (.or (boundLit (!b) t) (boundLit b' t'))) else none
        else []
  else []

section
variable {M : SmtModel} {x : SmtTerm} {n : Int}

theorem boundOf_eval (hx : __smtx_model_eval M x = .Numeral n) {t : SmtTerm} {b : Bool} {d : Int}
    (h : boundOf x t = some (b, d)) : __smtx_model_eval M t = .Boolean (b == decide (d ≤ n)) := by
  unfold boundOf at h
  split at h
  all_goals try cases h
  all_goals
    split at h
    all_goals try cases h
    all_goals
      split at h
      swap
      · cases h
      next hax =>
      cases h
      subst hax
      simp only [__smtx_model_eval, hx]
      simp only [__smtx_model_eval_leq, __smtx_model_eval_lt, __smtx_model_eval_geq, __smtx_model_eval_gt,
        native_zleq, native_zlt, SmtValue.Boolean.injEq]
      rw [Bool.eq_iff_iff]
      first
      | (simp; exact Int.lt_add_one_iff.symm)
      | (simp; exact Int.add_one_le_iff.symm)
      | simp

theorem equalTo_eval (hx : __smtx_model_eval M x = .Numeral n) {t : SmtTerm} {d : Int}
    (h : equalTo x t = some d) : __smtx_model_eval M t = .Boolean (decide (n = d)) := by
  unfold equalTo at h
  split at h
  swap
  · cases h
  split at h
  all_goals try cases h
  all_goals
    split at h
    swap
    · cases h
    next hax =>
    cases h
    subst hax
    simp only [__smtx_model_eval, hx]
    simp [__smtx_model_eval_eq, native_veq, eq_comm]

theorem boundLit_eval {t : SmtTerm} {c : Bool} (h : __smtx_model_eval M t = .Boolean c) (b : Bool) :
    __smtx_model_eval M (boundLit b t) = .Boolean (b == c) := by
  cases b <;> cases c <;> simp [boundLit, __smtx_model_eval, h, __smtx_model_eval_not, native_not]

theorem or_eval {s t : SmtTerm} {b c : Bool} (hs : __smtx_model_eval M s = .Boolean b) (ht : __smtx_model_eval M t = .Boolean c) :
    __smtx_model_eval M (.or s t) = .Boolean (b || c) := by
  simp [__smtx_model_eval, hs, ht, __smtx_model_eval_or, native_or]

/-- The clauses of `boundClauses` hold. -/
theorem boundClauses_hold [Inox.Bridge.FunCodes] (hty : LogosTyping) (hw : model_wf M) (x : SmtTerm) (ts : List SmtTerm) :
    ∀ c ∈ boundClauses x ts, __smtx_model_eval M c = .Boolean true := by
  intro c hc
  unfold boundClauses at hc
  split at hc
  swap
  · cases hc
  next hT =>
  obtain ⟨n, hn⟩ := Inox.Bridge.int_of_typeof (w := __smtx_model_eval M x) (by
    rw [(hty.1 M x hw (by rw [hT]; simp)).1, hT])
  have hb : ∀ q ∈ ts.filterMap fun t => (boundOf x t).map (t, ·),
      __smtx_model_eval M q.1 = .Boolean (q.2.1 == decide (q.2.2 ≤ n)) := by
    intro q hq
    obtain ⟨t, -, hq⟩ := List.mem_filterMap.mp hq
    obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.mp hq
    exact boundOf_eval hn hp
  have he : ∀ q ∈ ts.filterMap fun t => (equalTo x t).map (t, ·),
      __smtx_model_eval M q.1 = .Boolean (decide (n = q.2)) := by
    intro q hq
    obtain ⟨t, -, hq⟩ := List.mem_filterMap.mp hq
    obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.mp hq
    exact equalTo_eval hn hp
  rcases List.mem_append.mp hc with hc | hc
  · obtain ⟨⟨t, b, d⟩, h1, hc⟩ := List.mem_flatMap.mp hc
    obtain ⟨⟨t', b', d'⟩, h2, hc⟩ := List.mem_filterMap.mp hc
    simp only at hc
    split at hc
    swap
    · cases hc
    next hd =>
    cases hc
    rw [or_eval (boundLit_eval (hb _ h1) _) (boundLit_eval (hb _ h2) _)]
    have := hd.1
    by_cases h : d ≤ n
    · have h' : d' ≤ n := by omega
      cases b <;> cases b' <;> simp [h, h']
    · cases b <;> simp [h]
  obtain ⟨⟨e, d⟩, h0, hc⟩ := List.mem_flatMap.mp hc
  obtain ⟨⟨t, b, d'⟩, h1, hc⟩ := List.mem_flatMap.mp hc
  rcases List.mem_cons.mp hc with rfl | hc
  · have hz := boundLit_eval (he _ h0) false
    rw [show (SmtTerm.not e) = boundLit false e from rfl, or_eval hz (boundLit_eval (hb _ h1) _)]
    by_cases h : n = d
    · subst h
      by_cases h' : d' ≤ n <;> cases b <;> simp [h']
    · simp [h]
  split at hc
  swap
  · cases hc
  next hd =>
  subst hd
  obtain ⟨⟨t', b', d''⟩, h2, hc⟩ := List.mem_filterMap.mp hc
  simp only at hc
  split at hc
  swap
  · cases hc
  next hd =>
  cases hc
  subst hd
  rw [or_eval (he _ h0) (or_eval (boundLit_eval (hb _ h1) _) (boundLit_eval (hb _ h2) _))]
  by_cases h : n = d'
  · simp [h]
  · by_cases h' : d' ≤ n
    · have h2 : d' + 1 ≤ n := by
        have := lt_of_le_of_ne h' (Ne.symm h)
        omega
      rw [decide_eq_true h2, decide_eq_true h', decide_eq_false h]
      cases b <;> cases b' <;> rfl
    · cases b <;> simp [h']

end

end Inox.Joined
