/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Rules.Coverage.GeneratorReach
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
# The values of the conditions where the literals don't clash

`red_of_dec` gives a term the value that the literals derive for it (`Dec`) where they are coherent: no term
gets both values. The checker doesn't ask for that: where the literals clash (`clashK`), it accepts the case,
as the blocker can't hold. `red_of_dec_clash` does without coherence, where `clashK` sees no clash: a literal of
a connective whose operands reduce to values that give it the opposite one is a clash (`connVal`).
-/

namespace Inox.Rules.Coverage.Gen

open SmtEval Smtm Inox Inox.Fresh Inox.Bridge

section
variable {K : List (SmtTerm × Bool)}

theorem clashK_of_known {t : SmtTerm} {v : Bool} (hm : (t, v) ∈ K) (hk : known K t = some (!v)) :
    clashK K = true := by
  unfold clashK
  simp only [Bool.or_eq_true, List.any_eq_true]
  exact .inl (.inl ⟨_, hm, by simp [hk]⟩)

theorem clashK_of_bool {v : Bool} (hm : (.Boolean v, !v) ∈ K) : clashK K = true := by
  unfold clashK
  simp only [Bool.or_eq_true, List.any_eq_true]
  exact .inl (.inl ⟨_, hm, by simp⟩)

theorem clashK_of_conn {t : SmtTerm} {v : Bool} (hm : (t, v) ∈ K) (hc : connVal K t = some (!v)) :
    clashK K = true := by
  unfold clashK
  simp only [Bool.or_eq_true, List.any_eq_true]
  exact .inr ⟨_, hm, by simp [hc]⟩

/-- A literal of a connective, whose operands reduce to the values `vs`, has the value of the connective on them. -/
theorem conn_val (hcl : clashK K = false) {t : SmtTerm} {v v' : Bool} (hk : known K t = some v')
    (hc : connVal K t = some v) : v' = v := by
  have hm := mem_of_known hk
  cases v <;> cases v' <;> first | rfl | (rw [clashK_of_conn hm hc] at hcl; cases hcl)

/-- Where the literals don't clash, a literal gives its term its value. -/
theorem red_of_mem (hcl : clashK K = false) {t : SmtTerm} {v : Bool} (hm : (t, v) ∈ K) :
    red K t = .Boolean v := by
  obtain ⟨v', hk⟩ := Option.isSome_iff_exists.mp (known_of_mem hm)
  rw [red_of_known hk]
  cases v <;> cases v' <;> first | rfl | (rw [clashK_of_known hm hk] at hcl; cases hcl)

theorem red_bool_of_clash (hcl : clashK K = false) (v : Bool) : red K (.Boolean v) = .Boolean v := by
  cases hk : known K (.Boolean v) with
  | some v' =>
    rw [red_of_known hk]
    have hm := mem_of_known hk
    cases v <;> cases v' <;> first | rfl | (rw [clashK_of_bool hm] at hcl; cases hcl)
  | none => unfold red; rw [red_lookup_none hk]; rfl

/-- **The literals give a term the value that they derive for it, where they don't clash** (`clashK`), without
coherence. -/
theorem red_of_dec_clash (hcl : clashK K = false) {t : SmtTerm} {v : Bool} (h : Dec K t v) :
    red K t = .Boolean v := by
  induction h with
  | mem h => exact red_of_mem hcl h
  | lit v => exact red_bool_of_clash hcl v
  | not hx ih =>
    rename_i x u
    cases hk : known K (.not x) with
    | some v' =>
      rw [red_of_known hk, conn_val hcl hk (v := !u) (by simp [connVal, ih])]
    | none => unfold red; rw [red_lookup_none hk, ih]; rfl
  | andT hx hy ihx ihy =>
    rename_i x y
    cases hk : known K (.and x y) with
    | some v' => rw [red_of_known hk, conn_val hcl hk (v := true) (by simp [connVal, ihx, ihy])]
    | none => unfold red; rw [red_lookup_none hk, ihx, ihy]; simp [andR, typeof_boolean]
  | andF hx hy hv ihx ihy =>
    rename_i x y vx vy
    cases hk : known K (.and x y) with
    | some v' => rw [red_of_known hk, conn_val hcl hk (v := false) (by simp [connVal, ihx, ihy, hv])]
    | none =>
      unfold red; rw [red_lookup_none hk, ihx, ihy]
      revert hv; cases vx <;> cases vy <;> simp [andR, typeof_boolean]
  | orT hx hy hv ihx ihy =>
    rename_i x y vx vy
    cases hk : known K (.or x y) with
    | some v' => rw [red_of_known hk, conn_val hcl hk (v := true) (by simp [connVal, ihx, ihy, hv])]
    | none =>
      unfold red; rw [red_lookup_none hk, ihx, ihy]
      revert hv; cases vx <;> cases vy <;> simp [orR, typeof_boolean]
  | orF hx hy ihx ihy =>
    rename_i x y
    cases hk : known K (.or x y) with
    | some v' => rw [red_of_known hk, conn_val hcl hk (v := false) (by simp [connVal, ihx, ihy])]
    | none => unfold red; rw [red_lookup_none hk, ihx, ihy]; simp [orR, typeof_boolean]
  | impT hx hy hv ihx ihy =>
    rename_i a q va vq
    cases hk : known K (.imp a q) with
    | some v' => rw [red_of_known hk, conn_val hcl hk (v := true) (by simp [connVal, ihx, ihy, hv])]
    | none =>
      unfold red; rw [red_lookup_none hk, ihx, ihy]
      revert hv; cases va <;> cases vq <;> simp [impR, typeof_boolean]
  | impF hx hy ihx ihy =>
    rename_i a q
    cases hk : known K (.imp a q) with
    | some v' => rw [red_of_known hk, conn_val hcl hk (v := false) (by simp [connVal, ihx, ihy])]
    | none => unfold red; rw [red_lookup_none hk, ihx, ihy]; simp [impR, typeof_boolean]

end

end Inox.Rules.Coverage.Gen
