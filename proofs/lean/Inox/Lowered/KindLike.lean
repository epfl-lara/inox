/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Lowered.TypingOf
import all Inox.Semantics

@[expose] public section


/-!
# Kinds up to the graphs of their function values

A kind `.fn h n` of function values names the graph `h` that applies them. The link picks a graph
for each function variable of the input, while a type has one typing symbol in the query, which
holds of the values of all the variables of that type.

- `LK.like`: the kinds are the same up to these graphs.
- `LK.noFn`: the kind has no function values that are lowered to closures. It is then the only
  one like it (`like_eq`).
- `TypingAt`: the typing of a lowered value (`TypingOf`) at one of the kinds like `k`, which is
  the typing at `k` where that has no function values (`typingAt_iff`).
-/

namespace Inox.Lowered

open Inox.Semantics

mutual
/-- The kinds `k` and `k'` are the same up to the graphs that apply their function values. -/
def LK.like : LK → LK → Bool
  | .fn _ n, .fn _ n' => n == n'
  | .tuple ks, .tuple ks' => LK.likes ks ks'
  | .tupd c ks, .tupd c' ks' => c == c' && LK.likes ks ks'
  | .mset A e, .mset A' e' => optTyEq A A' && LK.like e e'
  | .mmap A B k w, .mmap A' B' k' w' =>
    optTyEq A A' && optTyEq B B' && LK.like k k' && LK.like w w'
  | k, k' => k.eqB k'
/-- `LK.like` of the kinds of each component. -/
def LK.likes : List LK → List LK → Bool
  | [], [] => true
  | k :: ks, k' :: ks' => LK.like k k' && LK.likes ks ks'
  | _, _ => false
end

mutual
/-- The values of the kind `k` have no function values that are lowered to closures. -/
def LK.noFn : LK → Bool
  | .fn _ _ => false
  | .tuple ks | .tupd _ ks => LK.noFns ks
  | .mset _ e => LK.noFn e
  | .mmap _ _ k w => LK.noFn k && LK.noFn w
  | _ => true
/-- `LK.noFn` of each of the kinds. -/
def LK.noFns : List LK → Bool
  | [] => true
  | k :: ks => LK.noFn k && LK.noFns ks
end

mutual
theorem like_refl : ∀ k : LK, k.like k = true
  | .fn _ _ => by simp [LK.like]
  | .tuple ks => by simp only [LK.like]; exact likes_refl ks
  | .tupd c ks => by simp only [LK.like, beq_self_eq_true, Bool.true_and]; exact likes_refl ks
  | .mset A e => by simp only [LK.like, optTyEq_refl, like_refl e, Bool.and_self]
  | .mmap A B k w => by simp only [LK.like, optTyEq_refl, like_refl k, like_refl w, Bool.and_self]
  | .int | .prim | .any | .data _ | .code _ | .wrap _ | .bool | .bv _ _ | .char | .real | .unit
  | .sbv _ | .fp _ _ | .rm | .str | .truth => by
    simp [LK.like, LK.eqB]
theorem likes_refl : ∀ ks : List LK, LK.likes ks ks = true
  | [] => rfl
  | k :: ks => by simp only [LK.likes, like_refl k, likes_refl ks, Bool.and_self]
end

mutual
/-- A kind without function values is the only one like it. -/
theorem like_eq : ∀ {k k' : LK}, k.noFn = true → k.like k' = true → k' = k
  | .fn _ _, _, h, _ => by simp [LK.noFn] at h
  | .tuple ks, k', h, e => by
    simp only [LK.noFn] at h
    cases k' <;> simp only [LK.like, LK.eqB, Bool.false_eq_true] at e
    rw [likes_eq h e]
  | .tupd c ks, k', h, e => by
    simp only [LK.noFn] at h
    cases k' <;> simp only [LK.like, LK.eqB, Bool.false_eq_true, Bool.and_eq_true, beq_iff_eq] at e
    rw [e.1, likes_eq h e.2]
  | .mset A el, k', h, e => by
    simp only [LK.noFn] at h
    cases k' <;> simp only [LK.like, LK.eqB, Bool.false_eq_true, Bool.and_eq_true] at e
    rw [optTyEq_eq e.1, like_eq h e.2]
  | .mmap A B k w, k', h, e => by
    simp only [LK.noFn, Bool.and_eq_true] at h
    cases k' <;> simp only [LK.like, LK.eqB, Bool.false_eq_true, Bool.and_eq_true] at e
    rw [optTyEq_eq e.1.1.1, optTyEq_eq e.1.1.2, like_eq h.1 e.1.2, like_eq h.2 e.2]
  | .int, _, _, e | .prim, _, _, e | .any, _, _, e | .data _, _, _, e | .code _, _, _, e
  | .wrap _, _, _, e | .bool, _, _, e | .bv _ _, _, _, e | .char, _, _, e | .real, _, _, e
  | .unit, _, _, e | .sbv _, _, _, e | .fp _ _, _, _, e | .rm, _, _, e | .str, _, _, e
  | .truth, _, _, e => by
    simp only [LK.like] at e
    exact (LK.eqB_eq _ _ e).symm
theorem likes_eq : ∀ {ks ks' : List LK}, LK.noFns ks = true → LK.likes ks ks' = true → ks' = ks
  | [], [], _, _ => rfl
  | [], _ :: _, _, e | _ :: _, [], _, e => by simp [LK.likes] at e
  | k :: ks, k' :: ks', h, e => by
    simp only [LK.noFns, Bool.and_eq_true] at h
    simp only [LK.likes, Bool.and_eq_true] at e
    rw [like_eq h.1 e.1, likes_eq h.2 e.2]
end

/-- Kinds that are alike have tables at the same stored types. -/
theorem like_isTab {k k' : LK} (h : k.like k' = true) : k'.isTab = k.isTab := by
  cases k <;> cases k' <;> first
    | rfl
    | (simp only [LK.like] at h; rw [LK.eqB_eq _ _ h])

mutual
/-- A kind like one without tables has none (`LK.tabFree`). -/
theorem like_tabFree : ∀ {k k' : LK}, k.like k' = true → k.tabFree = true → k'.tabFree = true
  | .tuple ks, k', e, h => by
    cases k' <;> simp only [LK.like, LK.eqB, Bool.false_eq_true] at e
    simp only [LK.tabFree] at h ⊢; exact likes_tabFree e h
  | .tupd c ks, k', e, h => by
    cases k' <;> simp only [LK.like, LK.eqB, Bool.false_eq_true, Bool.and_eq_true] at e
    simp only [LK.tabFree] at h ⊢; exact likes_tabFree e.2 h
  | .mset A el, k', e, h => by
    cases k' <;> simp only [LK.like, LK.eqB, Bool.false_eq_true, Bool.and_eq_true] at e
    simp only [LK.tabFree] at h ⊢; exact like_tabFree e.2 h
  | .mmap A B k w, k', e, h => by
    cases k' <;> simp only [LK.like, LK.eqB, Bool.false_eq_true, Bool.and_eq_true] at e
    simp only [LK.tabFree, Bool.and_eq_true] at h ⊢
    refine ⟨⟨?_, like_tabFree e.1.2 h.1.2⟩, like_tabFree e.2 h.2⟩
    rw [← optTyEq_eq e.1.1.1]; simpa only [tabAtB, like_isTab e.1.2] using h.1.1
  | .fn _ _, k', e, _ => by
    cases k' <;> simp [LK.like, LK.eqB, LK.tabFree] at e ⊢
  | .int, k', e, h | .prim, k', e, h | .any, k', e, h | .data _, k', e, h | .code _, k', e, h
  | .wrap _, k', e, h | .bool, k', e, h | .bv _ _, k', e, h | .char, k', e, h | .real, k', e, h
  | .unit, k', e, h | .sbv _, k', e, h | .fp _ _, k', e, h | .rm, k', e, h | .str, k', e, h
  | .truth, k', e, h => by
    simp only [LK.like] at e
    rw [← LK.eqB_eq _ _ e]; exact h
theorem likes_tabFree : ∀ {ks ks' : List LK}, LK.likes ks ks' = true → LK.tabFrees ks = true →
    LK.tabFrees ks' = true
  | [], [], _, _ => rfl
  | k :: ks, k' :: ks', e, h => by
    simp only [LK.likes, LK.tabFrees, Bool.and_eq_true] at e h ⊢
    exact ⟨like_tabFree e.1 h.1, likes_tabFree e.2 h.2⟩
  | [], _ :: _, e, _ | _ :: _, [], e, _ => by simp [LK.likes] at e
end

/-- The value `v'` of the lowered program is the lowering of a value of the type `T` in `env`, at
the kind `k` or one like it. -/
def TypingAt (O : Oracle) (P : Program) (K : CMap) (C : Codes) (env : Env) (k : LK)
    (T : Ty) (v' : Value) : Prop :=
  ∃ k', k.like k' = true ∧ TypingOf O P K C env k' T v'

theorem typingAt_of {O : Oracle} {P : Program} {K : CMap} {C : Codes} {env : Env}
    {k : LK} {T : Ty} {v' : Value} (h : TypingOf O P K C env k T v') :
    TypingAt O P K C env k T v' :=
  ⟨k, like_refl k, h⟩

/-- `TypingAt`, where the codes of the function values in `v'` are of those that `CT` accepts. -/
def TypingAtC (O : Oracle) (P : Program) (K : CMap) (C : Codes) (CT : DCodes) (env : Env) (k : LK)
    (T : Ty) (v' : Value) : Prop :=
  ∃ k', k.like k' = true ∧ ∃ v, O.has_type P env v T = true ∧ VK K C k' v v' CT

theorem TypingAtC.at {O : Oracle} {P : Program} {K : CMap} {C : Codes} {CT : DCodes} {env : Env}
    {k : LK} {T : Ty} {v' : Value} (h : TypingAtC O P K C CT env k T v') :
    TypingAt O P K C env k T v' :=
  let ⟨k', hk, v, ht, hv⟩ := h
  ⟨k', hk, v, ht, vk_all hv⟩

/-- At a kind without function values, `TypingAt` is `TypingOf`. -/
theorem typingAt_iff {O : Oracle} {P : Program} {K : CMap} {C : Codes} {env : Env}
    {k : LK} {T : Ty} {v' : Value} (hk : k.noFn = true) :
    TypingAt O P K C env k T v' ↔ TypingOf O P K C env k T v' :=
  ⟨fun ⟨_, hl, h⟩ => like_eq hk hl ▸ h, typingAt_of⟩

/-- The codes `CF T` of the function values of each type `T`, at which the typing symbol of `T` reads
them, are among the codes `C`, and those that `CT` accepts for a kind that `ok` allows for `T` are
of `CF T`. -/
structure CodesAtTy (O : Oracle) (Ps : Program) (K : CMap) (C : Codes) (CT : DCodes)
    (CF : Ty → Codes) (ok : Ty → LK → Bool) : Prop where
  le : ∀ T, CodesLe (CF T) C
  vk : ∀ {T : Ty} {k : LK} {vars : List Binding} {v v' : Value}, ok T k = true →
    O.has_type Ps (.Env [] vars) v T = true → VK K C k v v' CT → VK K (CF T) k v v' CT

end Inox.Lowered
