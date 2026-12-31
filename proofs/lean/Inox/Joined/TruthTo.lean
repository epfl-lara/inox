/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Levels
import all Inox.FEval
import all Inox.Semantics

@[expose] public section

/-!
# Bodies that keep the truth of other ones

A call of a predicate holds or fails as its body does. The body may be replaced by one that holds and
fails where it does, though its value, a proposition, is another one (`TruthTo`). A predicate may call
itself, so the calls of the new body have to be smaller than the call whose body it is: a value is
evaluated with a fuel `j`, and where it is a proposition, that is read with a fuel `r` (`ReadA`), and
the new body needs no more of `r`, or no more of `j` with the same `r` (`Below`). The calls of a body
are evaluated with less than the fuel of its call, and read with the same or, in a proposition of the
body, with less.
-/

namespace Inox.Joined

open Inox.Semantics Inox.FMono

section
variable {A : Asm} {G : Graph} {O : Oracle} {P : Program}

/-- The value of `e`, evaluated with the fuel `j`, holds or fails, as `b` says, where it is read with
the fuel `r`. -/
def ReadA (A : Asm) (G : Graph) (O : Oracle) (P : Program) (r j : Int) (env : Env) (e : Expr)
    (b : Bool) : Prop :=
  leafT (fevalA A G O P j env e)
    (fun t penv => if propForm t then ftruthA A G O P r penv t else .Stuck) = .Ok b

theorem ReadA.val {r j : Int} {env : Env} {e : Expr} {b : Bool} (h : ReadA A G O P r j env e b) :
    ∃ v, fevalA A G O P j env e = .Ok v ∧
      leafT (.Ok v) (fun t penv => if propForm t then ftruthA A G O P r penv t else .Stuck) = .Ok b := by
  unfold ReadA at h
  cases hv : fevalA A G O P j env e with
  | Ok v => rw [hv] at h; exact ⟨v, rfl, h⟩
  | Stuck => rw [hv] at h; cases h
  | OutOfFuel => rw [hv] at h; cases h

theorem ReadA.of_val {r j : Int} {env : Env} {e : Expr} {b : Bool} {v : Value}
    (hv : fevalA A G O P j env e = .Ok v)
    (h : leafT (.Ok v) (fun t penv => if propForm t then ftruthA A G O P r penv t else .Stuck) = .Ok b) :
    ReadA A G O P r j env e b := by
  unfold ReadA; rw [hv]; exact h

/-- Reading a value with more fuel. -/
theorem read_up (hO : O.Sound) {r r' : Int} (hr : r ≤ r') {v : Value} {b : Bool}
    (h : leafT (.Ok v) (fun t penv => if propForm t then ftruthA A G O P r penv t else .Stuck) = .Ok b) :
    leafT (.Ok v) (fun t penv => if propForm t then ftruthA A G O P r' penv t else .Stuck) = .Ok b := by
  cases v <;> simp only [leafT] at h ⊢ <;> try exact h
  split at h
  · next hp => rw [ite_eq_left hp]; exact (ftruth_mono_allA hO (Asm.Le.refl A) hr _ _).ok h
  · cases h

theorem ReadA.up (hO : O.Sound) {r r' j j' : Int} (hr : r ≤ r') (hj : j ≤ j') {env : Env} {e : Expr}
    {b : Bool} (h : ReadA A G O P r j env e b) : ReadA A G O P r' j' env e b := by
  obtain ⟨v, hv, h⟩ := h.val
  exact .of_val ((feval_mono_allA hO (Asm.Le.refl A) hj e env).ok hv) (read_up hO hr h)

/-- A proposition is its own value, which needs no fuel. -/
theorem readA_prop (hA : Inox.FLocal.ALocal A) {r j : Int} {env : Env} {e : Expr} {b : Bool}
    (hp : propForm e = true) : ReadA A G O P r j env e b ↔ ftruthA A G O P r env e = .Ok b := by
  unfold ReadA
  rw [feval_propForm hp]
  simp only [leafT, hp, ite_true, Inox.FLocal.ftruth_capture hA]

/-- An expression that isn't a proposition is read with less fuel than it is evaluated with. -/
theorem readA_leaf {m : Int} (hm : 0 < m) {env : Env} {e : Expr} {b : Bool} (hp : propForm e = false) :
    ftruthA A G O P m env e = .Ok b ↔ ReadA A G O P (m - 1) m env e b := by
  rw [ftruthA_leaf _ _ _ _ _ _ hp]
  unfold ReadA
  simp only [ite_eq_right (show ¬ m ≤ 0 by omega)]

/-- The fuels `r'` and `j'` are below `r` and `j`. -/
def Below (r j r' j' : Int) : Prop := 0 ≤ r' ∧ r' ≤ r ∧ j' ≤ r' + 1 ∧ (r' = r → j' ≤ max j 0)

theorem Below.refl {r j : Int} (hr : 0 ≤ r) (hj : j ≤ r + 1) : Below r j r j :=
  ⟨hr, Int.le_refl _, hj, fun _ => by omega⟩

theorem Below.trans {r j r' j' r'' j'' : Int} (h : Below r j r' j') (h' : Below r' j' r'' j'') :
    Below r j r'' j'' := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  obtain ⟨h1', h2', h3', h4'⟩ := h'
  refine ⟨h1', by omega, h3', fun h => ?_⟩
  have e : r' = r := by omega
  have := h4 e
  have := h4' (by omega)
  omega

/-- What holds or fails with the fuel `r`, read as a value, is below `r` with any `j`. -/
theorem readA_of_truth (hA : Inox.FLocal.ALocal A) {r j : Int} (hr : 0 ≤ r) (hj : j ≤ r + 1) {env : Env}
    {e : Expr} {b : Bool} (h : ftruthA A G O P r env e = .Ok b) :
    ∃ r' j', Below r j r' j' ∧ ReadA A G O P r' j' env e b := by
  cases hp : propForm e with
  | true => exact ⟨r, j, .refl hr hj, (readA_prop hA hp).2 h⟩
  | false =>
    by_cases h0 : 0 < r
    · exact ⟨r - 1, r, ⟨by omega, by omega, by omega, fun h => by omega⟩, (readA_leaf h0 hp).1 h⟩
    · obtain rfl : r = 0 := by omega
      refine ⟨0, 0, ⟨by omega, by omega, by omega, fun _ => by omega⟩, ?_⟩
      rw [ftruthA_leaf _ _ _ _ _ _ hp] at h
      unfold ReadA
      cases hv : fevalA A G O P 0 env e with
      | Ok v => rw [hv] at h; cases v <;> simp_all [leafT]
      | Stuck => rw [hv] at h; cases h
      | OutOfFuel => rw [hv] at h; cases h

/-- What a value read with the fuel `r` says holds with one fuel more. -/
theorem truth_of_readA (hO : O.Sound) (hA : Inox.FLocal.ALocal A) {r j : Int} (hr : 0 ≤ r) (hj : j ≤ r + 1)
    {env : Env} {e : Expr} {b : Bool} (h : ReadA A G O P r j env e b) :
    ftruthA A G O P (r + 1) env e = .Ok b := by
  cases hp : propForm e with
  | true => exact (ftruth_mono_allA hO (Asm.Le.refl A) (by omega) _ _).ok ((readA_prop hA hp).1 h)
  | false =>
    rw [readA_leaf (by omega) hp, show r + 1 - 1 = r by omega]
    exact h.up hO (Int.le_refl _) hj

/-- `e'` holds and fails where `e` does in the environment `env`, with smaller fuels. -/
def TruthAt (A : Asm) (G : Graph) (O : Oracle) (P : Program) (env : Env) (e e' : Expr) : Prop :=
  ∀ r j b, 0 ≤ r → j ≤ r + 1 → ReadA A G O P r j env e b →
    ∃ r' j', Below r j r' j' ∧ ReadA A G O P r' j' env e' b

/-- `TruthAt` at each level of the truth of quantifiers and assumptions. -/
def TruthTo (G : Graph) (O : Oracle) (P : Program) (env : Env) (e e' : Expr) : Prop :=
  ∀ A, Lv G O P A → TruthAt A G O P env e e'

theorem TruthAt.refl {env : Env} (e : Expr) : TruthAt A G O P env e e :=
  fun r j _ hr hj h => ⟨r, j, .refl hr hj, h⟩

theorem TruthTo.refl {env : Env} (e : Expr) : TruthTo G O P env e e := fun _ _ => .refl e

theorem TruthAt.trans {env : Env} {e e' e'' : Expr} (h : TruthAt A G O P env e e')
    (h' : TruthAt A G O P env e' e'') : TruthAt A G O P env e e'' := by
  intro r j b hr hj hb
  obtain ⟨r1, j1, h1, hb⟩ := h r j b hr hj hb
  obtain ⟨r2, j2, h2, hb⟩ := h' r1 j1 b h1.1 h1.2.2.1 hb
  exact ⟨r2, j2, h1.trans h2, hb⟩

/-- An expression that has the value of another one holds and fails where it does. -/
theorem TruthAt.of_vals {env : Env} {e e' : Expr}
    (h : ∀ j v, fevalA A G O P j env e = .Ok v → fevalA A G O P j env e' = .Ok v) :
    TruthAt A G O P env e e' := by
  intro r j b hr hj hb
  obtain ⟨v, hv, hb⟩ := hb.val
  exact ⟨r, j, .refl hr hj, .of_val (h j v hv) hb⟩

/-- A proposition whose truth another expression keeps with the same fuel. -/
theorem TruthAt.of_truth (hA : Inox.FLocal.ALocal A) {env : Env} {e e' : Expr} (hp : propForm e = true)
    (h : ∀ m b, ftruthA A G O P m env e = .Ok b → ftruthA A G O P m env e' = .Ok b) :
    TruthAt A G O P env e e' :=
  fun r _ b hr hj hb => readA_of_truth hA hr hj (h r b ((readA_prop hA hp).1 hb))

/-- `TruthAt` of a part `a` of an expression that has the value of the part wherever `S` holds of the
fuel, as for a branch of a conditional whose condition has a value. -/
theorem TruthAt.part (hO : O.Sound) {S : Int → Prop} (hS : ∀ {j j'}, j ≤ j' → S j → S j')
    {env env1 : Env} {e e' a a' : Expr}
    (h1 : ∀ r j b, ReadA A G O P r j env e b → S j ∧ ReadA A G O P r j env1 a b)
    (h2 : ∀ r j b, S j → ReadA A G O P r j env1 a' b → ReadA A G O P r j env e' b)
    (h : (∃ j, S j) → TruthAt A G O P env1 a a') : TruthAt A G O P env e e' := by
  intro r j b hr hj hb
  obtain ⟨hs, hb⟩ := h1 r j b hb
  obtain ⟨r', j', ⟨h1', h2', h3', h4'⟩, hb⟩ := h ⟨j, hs⟩ r j b hr hj hb
  by_cases hrr : r' = r
  · have := h4' hrr
    exact ⟨r, max j j', ⟨hr, Int.le_refl _, by omega, fun _ => by omega⟩,
      h2 _ _ _ (hS (by omega) hs) (hb.up hO (by omega) (by omega))⟩
  · by_cases hjr : j ≤ r
    · exact ⟨r - 1, r, ⟨by omega, by omega, by omega, fun h => by omega⟩,
        h2 _ _ _ (hS hjr hs) (hb.up hO (by omega) (by omega))⟩
    · exact ⟨r, j, .refl hr hj, h2 _ _ _ hs (hb.up hO (by omega) (by omega))⟩

end

end Inox.Joined
