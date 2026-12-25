/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.NoAsm
import all Inox.Semantics

@[expose] public section

/-!
# The functions that assume nothing, whatever the interpretations are

`safeNamesU U P` computes the functions and constructors of `P` whose evaluation comes to no
`PropAssume`, as `safeFns` does, but it doesn't read the interpretations: it takes the uninterpreted
functions `U` as safe, and no others. Where these are, so are the names (`safeNamesU_le`). The rounds stop
where they remove no name.
-/

namespace Inox.Semantics

/-- The program without its interpretations. -/
def noInterps : Program → Program
  | .Program fs cs ss _ eq ft => .Program fs cs ss [] eq ft

/-- The names of `L` that are left where `safeStep` removes none, or after `k` rounds. -/
def safeStop (P : Program) : Nat → SafeL → SafeL
  | 0, L => L
  | k + 1, L =>
    let L' := safeStep P L
    if L'.fn.length == L.fn.length && L'.ct.length == L.ct.length then L else safeStop P k L'

/-- The functions and constructors whose evaluation comes to no `PropAssume` and calls no
uninterpreted functions but those of `U`, each with the number of its type arguments, computed from all names,
and checked. -/
def safeNamesU (U : List (Id × Nat)) (P : Program) : Safe :=
  let N := progNames P
  let L : SafeL := { safeStop (noInterps P) (N.fn.length + N.ct.length + 1) ⟨N.fn, U, N.ct⟩ with it := U }
  if safeOk L.toSafe (noInterps P) then L.toSafe else ⟨fun _ => false, fun _ => false, fun _ => false⟩

theorem safeNamesU_it {U : List (Id × Nat)} {P : Program} {f : Id × Nat}
    (h : (safeNamesU U P).it f = true) : f ∈ U := by
  unfold safeNamesU at h
  simp only at h
  split at h
  · simpa [SafeL.toSafe] using h
  · cases h

/-- The union of the names of `S` and `S'`. -/
def Safe.union (S S' : Safe) : Safe :=
  ⟨fun x => S.fn x || S'.fn x, fun x => S.it x || S'.it x, fun x => S.ct x || S'.ct x⟩

theorem Safe.le_union_left (S S' : Safe) : S.Le (S.union S') where
  fn _ h := by simp [Safe.union, h]
  it _ h := by simp [Safe.union, h]
  ct _ h := by simp [Safe.union, h]

theorem Safe.le_union_right (S S' : Safe) : S'.Le (S.union S') where
  fn _ h := by simp [Safe.union, h]
  it _ h := by simp [Safe.union, h]
  ct _ h := by simp [Safe.union, h]

/-- The names of `safeNamesU U P` are safe in `P`, where the uninterpreted functions of `U` are. -/
theorem safeNamesU_le {U : List (Id × Nat)} {P : Program} (hU : ∀ f ∈ U, (safeAll P).it f = true) :
    (safeNamesU U P).Le (safeAll P) := by
  have h : safeOk (safeNamesU U P) (noInterps P) = true := by
    unfold safeNamesU
    simp only
    split
    · assumption
    · exact safeOk_nil _
  have hA := safeIn_safeAll P
  have hU' : ∀ f, (safeNamesU U P).it f = true → (safeAll P).it f = true := fun f hf =>
    hU f (safeNamesU_it hf)
  generalize safeNamesU U P = S at h hU' ⊢
  generalize hSA : safeAll P = A at hA hU'
  suffices hs : SafeIn (S.union A) P by
    have hl := le_safeAll hs
    rw [hSA] at hl
    exact ⟨fun x hx => hl.fn x ((S.le_union_left A).fn x hx),
      fun x hx => hl.it x ((S.le_union_left A).it x hx),
      fun x hx => hl.ct x ((S.le_union_left A).ct x hx)⟩
  obtain ⟨fs, cs, ss, is, eq, ft⟩ := P
  simp only [SafeIn, noInterps, safeOk, Bool.and_eq_true, List.all_eq_true] at h hA ⊢
  refine ⟨⟨fun fd hm => ?_, fun i hm => ?_⟩, fun c hm => ?_⟩
  · have h1 := h.1.1 fd hm
    have h2 := hA.1.1 fd hm
    obtain ⟨f, _, _, _, _, _⟩ := fd
    simp only [Bool.or_eq_true, Bool.not_eq_true'] at h1 h2 ⊢
    cases hS : S.fn f
    · cases hA' : A.fn f
      · exact .inl (by simp [Safe.union, hS, hA'])
      · refine .inr ?_
        have h2 := h2.resolve_left (by simp [hA'])
        split at h2
        · exact noAsm_mono (S.le_union_right A) h2
        · rfl
    · refine .inr ?_
      have h1 := h1.resolve_left (by simp [hS])
      split at h1
      · exact noAsm_mono (S.le_union_left A) h1
      · rfl
  · have h2 := hA.1.2 i hm
    obtain ⟨f, tps, _, _, _, b⟩ := i
    simp only [Bool.or_eq_true, Bool.not_eq_true'] at h2 ⊢
    cases hA' : A.it (f, tps.length)
    · cases hS : S.it (f, tps.length)
      · exact .inl (by simp [Safe.union, hS, hA'])
      · rw [hU' _ hS] at hA'; cases hA'
    · exact .inr (noAsm_mono (S.le_union_right A) (h2.resolve_left (by simp [hA'])))
  · have h1 := h.2 c hm
    have h2 := hA.2 c hm
    obtain ⟨c, _, _⟩ := c
    simp only [Bool.or_eq_true, Bool.not_eq_true'] at h1 h2 ⊢
    cases hS : S.ct c
    · cases hA' : A.ct c
      · exact .inl (by simp [Safe.union, hS, hA'])
      · refine .inr ?_
        have h2 := h2.resolve_left (by simp [hA'])
        split at h2
        · exact invOk_mono (S.le_union_right A) h2
        · rfl
    · refine .inr ?_
      have h1 := h1.resolve_left (by simp [hS])
      split at h1
      · exact invOk_mono (S.le_union_left A) h1
      · rfl

/-- The interpretations of `f` at `k` type arguments are safe in `P`, where their bodies are. -/
theorem safeAll_it {P : Program} {f : Id} {k : Nat} (h : ∀ tps ps pts rt b,
      Interpretation.Interpretation f tps ps pts rt b ∈ (match P with | .Program _ _ _ is _ _ => is) →
        tps.length = k → noAsm (safeAll P) b = true) : (safeAll P).it (f, k) = true := by
  have hA := safeIn_safeAll P
  let S : Safe := ⟨fun _ => false, fun x => x == (f, k), fun _ => false⟩
  suffices hs : SafeIn (S.union (safeAll P)) P from
    (le_safeAll hs).it _ (by simp [S, Safe.union])
  have hr := S.le_union_right (safeAll P)
  obtain ⟨fs, cs, ss, is, eq, ft⟩ := P
  simp only [SafeIn, safeOk, Bool.and_eq_true, List.all_eq_true] at hA ⊢
  refine ⟨⟨fun fd hm => ?_, fun i hm => ?_⟩, fun c hm => ?_⟩
  · have h2 := hA.1.1 fd hm
    obtain ⟨g, _, _, _, _, _⟩ := fd
    simp only [Bool.or_eq_true, Bool.not_eq_true'] at h2 ⊢
    refine h2.imp (fun h => by simp [S, Safe.union, h]) fun h2 => ?_
    split at h2
    · exact noAsm_mono hr h2
    · rfl
  · have h2 := hA.1.2 i hm
    obtain ⟨g, tps, ps, pts, rt, b⟩ := i
    simp only [Bool.or_eq_true, Bool.not_eq_true'] at h2 ⊢
    by_cases hg : (g, tps.length) = (f, k)
    · obtain ⟨rfl, hk⟩ := Prod.mk.injEq .. ▸ hg
      exact .inr (noAsm_mono hr (h tps ps pts rt b hm hk))
    · exact h2.imp (fun h => by simp [S, Safe.union, h, hg]) (noAsm_mono hr)
  · have h2 := hA.2 c hm
    obtain ⟨c, _, _⟩ := c
    simp only [Bool.or_eq_true, Bool.not_eq_true'] at h2 ⊢
    refine h2.imp (fun h => by simp [S, Safe.union, h]) fun h2 => ?_
    split at h2
    · exact invOk_mono hr h2
    · rfl

end Inox.Semantics
