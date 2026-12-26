/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.CollsAsk
import all Inox.Semantics
import all Inox.Intended

@[expose] public section


/-!
# The equality of values across programs

The equality of values reads the program only through the custom equalities of its sorts: which
sorts have one (`sort_equality`), and what calling it gives. So two programs whose sorts have the
same custom equalities, which give the same results, compare values alike (`veq_congr`). In
particular, programs with the same constructors and sorts, none of which has an equality of its
own, compare values alike for every oracle that defines the functions that aren't questions as the
semantics does (`eqAlike_of_noEqs`).
-/

namespace Inox.Joined

open Inox.Semantics Inox.Semantics.Intended

section
variable {P P' : Program} {ce ce' : Id → List Ty → List Value → Result Value}

/-- One step of the equality of values reads the program only through its custom equalities and
the counts of the keys of maps. -/
theorem step_congr (hk : ∀ eq t xs ys, keysCover eq P t xs ys = keysCover eq P' t xs ys)
    (hs : ∀ c, sort_equality P c = sort_equality P' c)
    (hc : ∀ c f, sort_equality P c = some f → ∀ tps vs, ce f tps vs = ce' f tps vs)
    (eq : Value → Value → Result Bool) (a b : Value) :
    step eq P ce a b = step eq P' ce' a b := by
  cases a with
  | ADTV c tps xs =>
    cases b with
    | ADTV d tps' ys =>
      simp only [step, ← hs c]
      rcases h : sort_equality P c with _ | f
      · rfl
      · simp only [hc c f h]
    | _ => simp only [step]
  | _ => simp only [step, hk]

/-- The equality of values in `k` steps reads the program only through its custom equalities and
the counts of the keys of maps. -/
theorem veqN_congr (hk : ∀ eq t xs ys, keysCover eq P t xs ys = keysCover eq P' t xs ys)
    (hs : ∀ c, sort_equality P c = sort_equality P' c)
    (hc : ∀ c f, sort_equality P c = some f → ∀ tps vs, ce f tps vs = ce' f tps vs) :
    ∀ k, veqN P ce k = veqN P' ce' k
  | 0 => rfl
  | k + 1 => by
    funext a b
    simp only [veqN, veqN_congr hk hs hc k, step_congr hk hs hc]

/-- The equality of values reads the program only through its custom equalities and the counts of
the keys of maps. -/
theorem veq_congr (hk : ∀ eq t xs ys, keysCover eq P t xs ys = keysCover eq P' t xs ys)
    (hs : ∀ c, sort_equality P c = sort_equality P' c)
    (hc : ∀ c f, sort_equality P c = some f → ∀ tps vs, ce f tps vs = ce' f tps vs) :
    veq P ce = veq P' ce' := by
  funext a b
  simp only [veq, veqN_congr hk hs hc]

end

/-- Which sorts have a custom equality depends only on the constructors and the sorts. -/
theorem sort_equality_eq_of {P P' : Program} (hc : pCs P = pCs P') (hs : pSs P = pSs P') :
    sort_equality P = sort_equality P' := by
  obtain ⟨_, _, _, _, _, _⟩ := P
  obtain ⟨_, _, _, _, _, _⟩ := P'
  simp only [pCs, pSs] at hc hs
  subst hc hs
  rfl

/-- The counts of the keys of maps depend only on the constructors and the sorts. -/
theorem keysCover_eq_of {P P' : Program} (hc : pCs P = pCs P') (hs : pSs P = pSs P')
    (eq : Value → Value → Result Bool) (t : Ty) (xs ys : List MapEntry) :
    keysCover eq P t xs ys = keysCover eq P' t xs ys := by
  obtain ⟨_, _, _, _, _, _⟩ := P
  obtain ⟨_, _, _, _, _, _⟩ := P'
  simp only [pCs, pSs] at hc hs
  subst hc hs
  rfl

/-- No sort has an equality of its own. -/
def noEqs (ss : List ADTSort) : Bool :=
  ss.all fun | .Sort _ _ _ eq => eq.isNone

theorem lookup_sort_noEqs : ∀ {ss : List ADTSort} {s t : Id} {tps : List Id} {inv eq : Option Id},
    noEqs ss = true → lookup_sort ss s = .Ok (.Sort t tps inv eq) → eq = none
  | [], _, _, _, _, _, _, h => by simp only [lookup_sort, reduceCtorEq] at h
  | .Sort t' _ _ eq' :: ss, s, _, _, _, _, hn, h => by
    simp only [noEqs, List.all_cons, Bool.and_eq_true] at hn
    simp only [lookup_sort] at h
    split at h
    · simp only [Result.Ok.injEq, ADTSort.Sort.injEq] at h
      obtain ⟨-, -, -, rfl⟩ := h
      simpa using hn.1
    · exact lookup_sort_noEqs hn.2 h

/-- In a program whose sorts have no equality of their own, no constructor has one. -/
theorem sort_equality_none {P : Program} (h : noEqs (pSs P) = true) (c : Id) :
    sort_equality P c = none := by
  obtain ⟨_, cs, ss, _, _, _⟩ := P
  simp only [pSs] at h
  simp only [sort_equality]
  split
  · split
    · exact lookup_sort_noEqs h ‹_›
    · rfl
  · rfl

/-- The equality of values of the semantics doesn't depend on the program, past its constructors and
sorts and the custom equalities of its sorts: programs with the same constructors and sorts, whose
custom equalities the semantics evaluates alike, compare values alike. -/
theorem base_value_eq_congr {P P' : Program} (hcs : pCs P = pCs P') (hss : pSs P = pSs P')
    (hc : ∀ n c f, sort_equality P c = some f → ∀ tps vs, baseCall P n f tps vs = baseCall P' n f tps vs)
    (n : Int) : Oracle.base.value_eq P n = Oracle.base.value_eq P' n := by
  funext a b
  simp only [Oracle.base, mkOracle, veq_congr (keysCover_eq_of hcs hss)
    (fun c => by rw [sort_equality_eq_of hcs hss]) (hc n)]

/-- Oracles that define the functions that aren't questions as the semantics does compare values
alike in programs with the same constructors and sorts, whose custom equalities the semantics
evaluates alike. -/
theorem eqAlike_of_congr {O : Oracle} (hO : O.SoundRest) {P P' : Program}
    (hcs : pCs P = pCs P') (hss : pSs P = pSs P')
    (hc : ∀ n c f, sort_equality P c = some f → ∀ tps vs, baseCall P n f tps vs = baseCall P' n f tps vs) :
    EqAlike O P P' := fun n x y => by
  rw [soundRest_value_eq hO _ n rfl, soundRest_value_eq hO _ n rfl, base_value_eq_congr hcs hss hc]

/-- Oracles that define the functions that aren't questions as the semantics does compare values
alike in programs with the same constructors and sorts, none of which has an equality of its own. -/
theorem eqAlike_of_noEqs {O : Oracle} (hO : O.SoundRest) {P P' : Program} (hc : pCs P = pCs P')
    (hs : pSs P = pSs P') (h : noEqs (pSs P) = true) : EqAlike O P P' :=
  eqAlike_of_congr hO hc hs (fun _ c f hf => by rw [sort_equality_none h c] at hf; cases hf)

end Inox.Joined
