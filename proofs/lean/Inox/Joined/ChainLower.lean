/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Joined.ChainCodes

/-!
# Lowering along types respects classes

With codes that give function values of one step of a class one code (`CStep`), `lowerT` lowers
the values of one class at a type to one value: through tuples and data values position by
position, at function types by the codes. The other types are left to a hypothesis, which holds
where their lowering codes what they hold by classes too.
-/

namespace Inox.Joined

open Inox.Semantics Inox.Bridge Inox.Classes

variable {O : Oracle} {P : Program}

theorem tr_tuple_inv {Ts : List Ty} {xs ys : List Value}
    (h : TR O P (.TupleType Ts) (.TupleV xs) (.TupleV ys)) : TRL O P Ts xs ys := by
  cases h with
  | base h => simp [baseV] at h
  | tuple h => exact h

theorem tr_adt_inv {s : Id} {tps : List Ty} {c c' : Id} {t t' : List Ty} {xs ys : List Value}
    (h : TR O P (.ADTType s tps) (.ADTV c t xs) (.ADTV c' t' ys)) :
    c = c' ∧ t = t' ∧ ∃ Fs, ctorTys (pCs P) (pSs P) s tps c = some Fs ∧ TRL O P Fs xs ys := by
  cases h with
  | base h => simp [baseV] at h
  | adt hF h _ => exact ⟨rfl, rfl, _, hF, h⟩

theorem trl_inv {T : Ty} {Ts : List Ty} {x y : Value} {xs ys : List Value}
    (h : TRL O P (T :: Ts) (x :: xs) (y :: ys)) : TR O P T x y ∧ TRL O P Ts xs ys := by
  cases h with
  | cons h t => exact ⟨h, t⟩

section
variable {cd : Ty → Value → Int} {K : Id → Option Id}
  (hF : ∀ Ts U a b, CStep O P (.FunctionType Ts U) a b →
    cd (.FunctionType Ts U) a = cd (.FunctionType Ts U) b)
  (hX : ∀ T a b, CStep O P T a b → (∀ Ts, T ≠ .TupleType Ts) → (∀ s tps, T ≠ .ADTType s tps) →
    (∀ Ts U, T ≠ .FunctionType Ts U) →
    lowerT (pCs P) (pSs P) cd K T a = lowerT (pCs P) (pSs P) cd K T b)
include hF hX

mutual
/-- Values of one step of a class at `T` are lowered alike at `T`. -/
theorem lowerT_cstep : ∀ {T : Ty} {a b : Value}, TR O P T a b → TR O P T b a → TR O P T a a →
    TR O P T b b → lowerT (pCs P) (pSs P) cd K T a = lowerT (pCs P) (pSs P) cd K T b
  | _, _, _, .tuple h1, h2, h3, h4 => by
    simp only [lowerT]
    rw [lowerTs_cstep h1 (tr_tuple_inv h2) (tr_tuple_inv h3) (tr_tuple_inv h4)]
  | _, _, _, .adt hF1 h1 _, h2, h3, h4 => by
    obtain ⟨-, -, Fs2, hF2, h2⟩ := tr_adt_inv h2
    obtain ⟨-, -, Fs3, hF3, h3⟩ := tr_adt_inv h3
    obtain ⟨-, -, Fs4, hF4, h4⟩ := tr_adt_inv h4
    rw [hF1] at hF2 hF3 hF4
    cases hF2; cases hF3; cases hF4
    simp only [lowerT, hF1]
    rw [lowerTs_cstep h1 h2 h3 h4]
  | _, _, _, .fo hlev res bnd hrel hev ⟨ps, b, e, hf⟩ ⟨ps', b', e', hg⟩, h2, h3, h4 => by
    subst hf hg
    simp only [lowerT]
    rw [hF _ _ _ _ ⟨.fo hlev res bnd hrel hev ⟨ps, b, e, rfl⟩ ⟨ps', b', e', rfl⟩, h2, h3, h4⟩]
  | _, _, _, h1@(.clo ..), h2, h3, h4 => by
    simp only [lowerT]
    rw [hF _ _ _ _ ⟨h1, h2, h3, h4⟩]
  | _, _, _, h1@(.base _), h2, h3, h4 => rfl
  | _, _, _, h1@(.prop ..), h2, h3, h4 => hX _ _ _ ⟨h1, h2, h3, h4⟩ (by simp) (by simp) (by simp)
  | _, _, _, h1@(.set _), h2, h3, h4 => hX _ _ _ ⟨h1, h2, h3, h4⟩ (by simp) (by simp) (by simp)
  | _, _, _, h1@(.bag _), h2, h3, h4 => hX _ _ _ ⟨h1, h2, h3, h4⟩ (by simp) (by simp) (by simp)
  | _, _, _, h1@(.map _ _), h2, h3, h4 => hX _ _ _ ⟨h1, h2, h3, h4⟩ (by simp) (by simp) (by simp)
/-- `lowerT_cstep` position by position. -/
theorem lowerTs_cstep : ∀ {Ts : List Ty} {xs ys : List Value}, TRL O P Ts xs ys →
    TRL O P Ts ys xs → TRL O P Ts xs xs → TRL O P Ts ys ys →
    lowerTs (pCs P) (pSs P) cd K Ts xs = lowerTs (pCs P) (pSs P) cd K Ts ys
  | _, _, _, .nil, _, _, _ => rfl
  | _, _, _, .cons h t, h2, h3, h4 => by
    obtain ⟨h2, t2⟩ := trl_inv h2
    obtain ⟨h3, t3⟩ := trl_inv h3
    obtain ⟨h4, t4⟩ := trl_inv h4
    simp only [lowerTs]
    rw [lowerT_cstep h h2 h3 h4, lowerTs_cstep t t2 t3 t4]
end

/-- Values of one class at `T` are lowered alike at `T`. -/
theorem lowerT_csame {T : Ty} {a b : Value} (h : CSame O P T a b) :
    lowerT (pCs P) (pSs P) cd K T a = lowerT (pCs P) (pSs P) cd K T b := by
  induction h with
  | step h => exact lowerT_cstep hF hX h.1 h.2.1 h.2.2.1 h.2.2.2
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

end

/-! ## Codes by classes that tell their type -/

open Classical in
/-- The code of a value used at the type `T`, which tells `T`: odd from the class of the value
at `T` where it is related to itself at `T`, even from the value otherwise, each with `T`. -/
noncomputable def chainCodeT (O : Oracle) (P : Program) (T : Ty) (v : Value) : Int :=
  if TR O P T v v then 2 * Inox.Countable.valueCode (.SetV T [crep O P T v]) + 1
  else 2 * Inox.Countable.valueCode (.SetV T [v])

/-- Values of one class at `T` have one code at `T`. -/
theorem chainCodeT_eq {T : Ty} {v w : Value} (h : CSame O P T v w) :
    chainCodeT O P T v = chainCodeT O P T w := by
  unfold chainCodeT
  rw [if_pos (csame_self h).1, if_pos (csame_self h).2, crep_eq h]

/-- Values of one code, at any types, are at one type, and are the same value or of one class
at that type. -/
theorem chainCodeT_inv {T T' : Ty} {v w : Value} (h : chainCodeT O P T v = chainCodeT O P T' w) :
    T = T' ∧ (v = w ∨ CSame O P T v w) := by
  unfold chainCodeT at h
  by_cases hv : TR O P T v v <;> by_cases hw : TR O P T' w w
  · rw [if_pos hv, if_pos hw] at h
    have hr := Inox.Countable.valueCode_inj (show Inox.Countable.valueCode (.SetV T [crep O P T v])
      = Inox.Countable.valueCode (.SetV T' [crep O P T' w]) by omega)
    simp only [Value.SetV.injEq, List.cons.injEq, and_true] at hr
    obtain ⟨rfl, hr⟩ := hr
    exact ⟨rfl, .inr (.trans (crep_same hv) (hr ▸ .symm (crep_same hw)))⟩
  · rw [if_pos hv, if_neg hw] at h; omega
  · rw [if_neg hv, if_pos hw] at h; omega
  · rw [if_neg hv, if_neg hw] at h
    have hr := Inox.Countable.valueCode_inj (show Inox.Countable.valueCode (.SetV T [v])
      = Inox.Countable.valueCode (.SetV T' [w]) by omega)
    simp only [Value.SetV.injEq, List.cons.injEq, and_true] at hr
    exact ⟨hr.1, .inl hr.2⟩

/-- Function values of one code at their type, applied to arguments of one class position by
position, have results of one class at the type of the results, the function value of the code
being related to itself. -/
theorem chainCodeT_apply (hO : O.Sound) {Ts : List Ty} {U : Ty} {f g : Value}
    (hc : chainCodeT O P (.FunctionType Ts U) f = chainCodeT O P (.FunctionType Ts U) g)
    (hg : TR O P (.FunctionType Ts U) g g) {xs ys : List Value} (hx : RelTs (CSame O P) Ts xs ys)
    {n m : Int} {a b : Value} (ha : apply O P true n f xs = .Ok a)
    (hb : apply O P true m g ys = .Ok b) : CSame O P U a b := by
  have hfg : CSame O P (.FunctionType Ts U) f g := by
    rcases (chainCodeT_inv hc).2 with rfl | h
    · exact .step ⟨hg, hg, hg, hg⟩
    · exact h
  obtain ⟨m', b', hb', hab⟩ := csame_apply hO hfg hx ha
  rw [apply_ok_unique hO hb' hb] at hab
  exact hab

end Inox.Joined
