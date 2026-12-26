/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.CountSorts
import all Inox.Semantics

@[expose] public section

/-!
# A depth that is always deep enough to count the values of a type

`count_upto ss cs k c t` unfolds the sorts at most `k` times along each path. A depth that only
depends on the number of sorts is not always enough: with `S0[T] = None | Some(T)` and
`S(n+1)[T] = C(Sn[Sn[T]])`, `Sn[Unit]` needs a depth of `2 ^ (n + 1) - 1`. This file computes a
depth from the sorts and the type (`keyDepth`) and proves that `count_upto` doesn't change above it
(`count_upto_stable`), so that it counts the values of the type exactly.

The depth of a sort (`sortDepths`) is one more than the greatest depth of the types of the fields of
its constructors, where the type parameters have the depth 0. It is computed by iterating over the
sorts (`iterDepths`), as many times as there are sorts and once more: a sort that reaches itself
through the types of its fields never gets a depth, and neither does a type that holds it. The
depth of a type of a sort with type arguments is that of the sort plus the greatest depth of the
arguments (`keyDepth`), which bounds the depth of the types of its fields once the arguments are
substituted (`keyDepth_subst`).
-/

namespace Inox.Semantics

/-- The greater of two depths, where both are known. -/
def omax : Option Nat → Option Nat → Option Nat
  | some a, some b => some (max a b)
  | _, _ => none

mutual
/-- A depth at which `count_upto` counts the values of `t` exactly, given the depths `D` of the
sorts that `count_upto` unfolds; `none` where one of them has none. -/
def keyDepth (ss : List ADTSort) (cs : List Constructor) (D : Id → Option Nat) : Ty → Option Nat
  | .TupleType ts => keysDepth ss cs D ts
  | .SetType u => keyDepth ss cs D u
  | .MapType u w => omax (keyDepth ss cs D u) (keyDepth ss cs D w)
  | .ADTType s ts =>
    if noCount ss cs s then some 0
    else
      match D s, keysDepth ss cs D ts with
      | some d, some m => some (d + m)
      | _, _ => none
  | .RefinementType _ u _ => keyDepth ss cs D u
  | .SigmaType ps u => omax (paramsKeyDepth ss cs D ps) (keyDepth ss cs D u)
  | _ => some 0
/-- The greatest depth of the types `ts`. -/
def keysDepth (ss : List ADTSort) (cs : List Constructor) (D : Id → Option Nat) : List Ty → Option Nat
  | [] => some 0
  | t :: ts => omax (keyDepth ss cs D t) (keysDepth ss cs D ts)
/-- The greatest depth of the types of the parameters `ps`. -/
def paramsKeyDepth (ss : List ADTSort) (cs : List Constructor) (D : Id → Option Nat) : List Param → Option Nat
  | [] => some 0
  | .Param _ t :: ps => omax (keyDepth ss cs D t) (paramsKeyDepth ss cs D ps)
end

/-- The greatest depth of the types of the fields of the constructors `xs` of the sort `s`. -/
def ctorsDepth (ss : List ADTSort) (cs : List Constructor) (D : Id → Option Nat) (s : Id) : List Constructor → Option Nat
  | [] => some 0
  | .Constructor _ s2 fs :: xs =>
    if s2 = s then omax (keysDepth ss cs D (param_types fs)) (ctorsDepth ss cs D s xs)
    else ctorsDepth ss cs D s xs

/-- One more iteration of the depths of the sorts. -/
def stepDepths (ss : List ADTSort) (cs : List Constructor) (D : Id → Option Nat) (s : Id) :
    Option Nat :=
  (ctorsDepth ss cs D s cs).map (· + 1)

/-- The depths of the sorts after `n` iterations. -/
def iterDepths (ss : List ADTSort) (cs : List Constructor) : Nat → Id → Option Nat
  | 0 => fun _ => none
  | n + 1 => stepDepths ss cs (iterDepths ss cs n)

/-- The depths of the sorts: a sort that doesn't reach itself through the types of its fields has
one after as many iterations as there are sorts. -/
def sortDepths (ss : List ADTSort) (cs : List Constructor) : Id → Option Nat :=
  iterDepths ss cs (ss.length + 1)

/-! ## The depths only grow more defined -/

/-- The depths `D'` keep those of `D`. -/
def DepthsLe (D D' : Id → Option Nat) : Prop := ∀ s d, D s = some d → D' s = some d

theorem omax_some {a b : Option Nat} {m : Nat} (h : omax a b = some m) :
    ∃ x y, a = some x ∧ b = some y ∧ m = max x y := by
  match a, b, h with
  | some x, some y, h => simp only [omax, Option.some.injEq] at h; exact ⟨x, y, rfl, rfl, h.symm⟩

mutual
theorem keyDepth_le {ss : List ADTSort} {cs : List Constructor} {D D' : Id → Option Nat} (h : DepthsLe D D') :
    ∀ (t : Ty) {d : Nat}, keyDepth ss cs D t = some d → keyDepth ss cs D' t = some d
  | .TupleType ts, d, e => by simp only [keyDepth] at e ⊢; exact keysDepth_le h ts e
  | .SetType u, d, e => by simp only [keyDepth] at e ⊢; exact keyDepth_le h u e
  | .MapType u w, d, e => by
    simp only [keyDepth] at e ⊢
    obtain ⟨x, y, hx, hy, rfl⟩ := omax_some e
    rw [keyDepth_le h u hx, keyDepth_le h w hy]; rfl
  | .ADTType s ts, d, e => by
    simp only [keyDepth] at e ⊢
    by_cases hn : noCount ss cs s = true
    · simp only [hn, ↓reduceIte] at e ⊢; exact e
    simp only [hn, ↓reduceIte, Bool.false_eq_true] at e ⊢
    cases hs : D s with
    | none => rw [hs] at e; cases e
    | some x =>
      cases hts : keysDepth ss cs D ts with
      | none => rw [hs, hts] at e; cases e
      | some y =>
        rw [hs, hts] at e
        rw [h s x hs, keysDepth_le h ts hts]
        exact e
  | .RefinementType _ u _, d, e => by simp only [keyDepth] at e ⊢; exact keyDepth_le h u e
  | .SigmaType ps u, d, e => by
    simp only [keyDepth] at e ⊢
    obtain ⟨x, y, hx, hy, rfl⟩ := omax_some e
    rw [paramsKeyDepth_le h ps hx, keyDepth_le h u hy]; rfl
  | .IntegerType, _, e | .BooleanType, _, e | .UnitType, _, e | .CharType, _, e
  | .RealType, _, e | .StringType, _, e | .BVType _ _, _, e | .FPType _ _, _, e
  | .RoundingModeType, _, e | .TypeParameter _, _, e | .BagType _, _, e
  | .FunctionType _ _, _, e | .PropType, _, e | .PiType _ _, _, e => by
    simp only [keyDepth] at e ⊢; exact e
theorem keysDepth_le {ss : List ADTSort} {cs : List Constructor} {D D' : Id → Option Nat} (h : DepthsLe D D') :
    ∀ (ts : List Ty) {d : Nat}, keysDepth ss cs D ts = some d → keysDepth ss cs D' ts = some d
  | [], d, e => by simp only [keysDepth] at e ⊢; exact e
  | t :: ts, d, e => by
    simp only [keysDepth] at e ⊢
    obtain ⟨x, y, hx, hy, rfl⟩ := omax_some e
    rw [keyDepth_le h t hx, keysDepth_le h ts hy]; rfl
theorem paramsKeyDepth_le {ss : List ADTSort} {cs : List Constructor} {D D' : Id → Option Nat} (h : DepthsLe D D') :
    ∀ (ps : List Param) {d : Nat}, paramsKeyDepth ss cs D ps = some d → paramsKeyDepth ss cs D' ps = some d
  | [], d, e => by simp only [paramsKeyDepth] at e ⊢; exact e
  | .Param _ t :: ps, d, e => by
    simp only [paramsKeyDepth] at e ⊢
    obtain ⟨x, y, hx, hy, rfl⟩ := omax_some e
    rw [keyDepth_le h t hx, paramsKeyDepth_le h ps hy]; rfl
end

theorem ctorsDepth_le {ss : List ADTSort} {cs : List Constructor} {D D' : Id → Option Nat} (h : DepthsLe D D') (s : Id) :
    ∀ (xs : List Constructor) {d : Nat}, ctorsDepth ss cs D s xs = some d →
      ctorsDepth ss cs D' s xs = some d
  | [], d, e => e
  | .Constructor _ s2 fs :: xs, d, e => by
    simp only [ctorsDepth] at e ⊢
    split at e
    · next hs =>
      simp only [hs, ↓reduceIte]
      obtain ⟨x, y, hx, hy, rfl⟩ := omax_some e
      rw [keysDepth_le h _ hx, ctorsDepth_le h s xs hy]; rfl
    · next hs => simp only [hs, ↓reduceIte]; exact ctorsDepth_le h s xs e

theorem stepDepths_le {ss : List ADTSort} {cs : List Constructor} {D D' : Id → Option Nat}
    (h : DepthsLe D D') : DepthsLe (stepDepths ss cs D) (stepDepths ss cs D') := by
  intro s d e
  simp only [stepDepths, Option.map_eq_some_iff] at e ⊢
  obtain ⟨x, hx, rfl⟩ := e
  exact ⟨x, ctorsDepth_le h s cs hx, rfl⟩

theorem iterDepths_succ (ss : List ADTSort) (cs : List Constructor) :
    ∀ n, DepthsLe (iterDepths ss cs n) (iterDepths ss cs (n + 1))
  | 0 => fun _ _ e => by simp [iterDepths] at e
  | n + 1 => stepDepths_le (iterDepths_succ ss cs n)

/-! ## The depths of the sorts bound those of their fields -/

/-- Each sort of a depth `d` has fields of depths below `d`. -/
def DepthsOk (ss : List ADTSort) (cs : List Constructor) (D : Id → Option Nat) : Prop :=
  ∀ s d, D s = some d → ∃ m, ctorsDepth ss cs D s cs = some m ∧ m + 1 ≤ d

theorem iterDepths_ok (ss : List ADTSort) (cs : List Constructor) :
    ∀ n, DepthsOk ss cs (iterDepths ss cs n)
  | 0 => fun _ _ e => by simp [iterDepths] at e
  | n + 1 => by
    intro s d e
    simp only [iterDepths, stepDepths, Option.map_eq_some_iff] at e
    obtain ⟨m, hm, rfl⟩ := e
    exact ⟨m, ctorsDepth_le (iterDepths_succ ss cs n) s cs hm, Nat.le_refl _⟩

theorem sortDepths_ok (ss : List ADTSort) (cs : List Constructor) :
    DepthsOk ss cs (sortDepths ss cs) :=
  iterDepths_ok ss cs _

/-! ## Substitutions and erasure keep the depths below the sum -/

section
variable {ss : List ADTSort} {cs : List Constructor} {D : Id → Option Nat}

theorem ctx_type_depth {m : Nat} : ∀ {σ : List Param},
    (∀ p ∈ σ, ∃ e, (match p with | .Param _ u => keyDepth ss cs D u) = some e ∧ e ≤ m) →
    ∀ x u, ctx_type σ x = some u → ∃ e, keyDepth ss cs D u = some e ∧ e ≤ m
  | [], _, x, u, h => by simp [ctx_type] at h
  | .Param y v :: σ, hσ, x, u, h => by
    simp only [ctx_type] at h
    split at h
    · cases h; exact hσ _ List.mem_cons_self
    · exact ctx_type_depth (fun p hp => hσ p (List.mem_cons_of_mem _ hp)) x u h

mutual
theorem keyDepth_subst {σ : List Param} {m : Nat}
    (hσ : ∀ p ∈ σ, ∃ e, (match p with | .Param _ u => keyDepth ss cs D u) = some e ∧ e ≤ m) :
    ∀ (t : Ty) {d : Nat}, keyDepth ss cs D t = some d →
      ∃ e, keyDepth ss cs D (subst_type σ t) = some e ∧ e ≤ d + m
  | .TypeParameter x, d, h => by
    simp only [subst_type]
    cases hx : ctx_type σ x with
    | none => exact ⟨0, by simp [keyDepth], by omega⟩
    | some u =>
      obtain ⟨e, he, hle⟩ := ctx_type_depth hσ x u hx
      exact ⟨e, he, by omega⟩
  | .TupleType ts, d, h => by
    simp only [keyDepth, subst_type] at h ⊢; exact keysDepth_subst hσ ts h
  | .SetType u, d, h => by
    simp only [keyDepth, subst_type] at h ⊢; exact keyDepth_subst hσ u h
  | .MapType u w, d, h => by
    simp only [keyDepth, subst_type] at h ⊢
    obtain ⟨x, y, hx, hy, rfl⟩ := omax_some h
    obtain ⟨a, ha, hal⟩ := keyDepth_subst hσ u hx
    obtain ⟨b, hb, hbl⟩ := keyDepth_subst hσ w hy
    exact ⟨max a b, by rw [ha, hb]; rfl, by omega⟩
  | .ADTType s ts, d, h => by
    simp only [keyDepth, subst_type] at h ⊢
    by_cases hn : noCount ss cs s = true
    · simp only [hn, ↓reduceIte] at h ⊢; exact ⟨0, rfl, by omega⟩
    simp only [hn, ↓reduceIte, Bool.false_eq_true] at h ⊢
    cases hs : D s with
    | none => rw [hs] at h; cases h
    | some x =>
      cases hts : keysDepth ss cs D ts with
      | none => rw [hs, hts] at h; cases h
      | some y =>
        rw [hs, hts] at h
        simp only [Option.some.injEq] at h
        obtain ⟨b, hb, hbl⟩ := keysDepth_subst hσ ts hts
        rw [hb]
        exact ⟨x + b, rfl, by omega⟩
  | .RefinementType _ u _, d, h => by
    simp only [keyDepth, subst_type] at h ⊢; exact keyDepth_subst hσ u h
  | .SigmaType ps u, d, h => by
    simp only [keyDepth, subst_type] at h ⊢
    obtain ⟨x, y, hx, hy, rfl⟩ := omax_some h
    obtain ⟨a, ha, hal⟩ := paramsKeyDepth_subst hσ ps hx
    obtain ⟨b, hb, hbl⟩ := keyDepth_subst hσ u hy
    obtain ⟨e, he, hel⟩ := keysDepth_append ha (show keysDepth ss cs D [subst_type σ u] = some (max b 0) by
      simp [keysDepth, hb, omax])
    exact ⟨e, he, by omega⟩
  | .PiType ps u, d, h => by
    simp only [subst_type]; exact ⟨0, by simp [keyDepth], by omega⟩
  | .FunctionType ts u, d, h => by
    simp only [subst_type]; exact ⟨0, by simp [keyDepth], by omega⟩
  | .BagType u, d, h => by
    simp only [subst_type]; exact ⟨0, by simp [keyDepth], by omega⟩
  | .IntegerType, _, h | .BooleanType, _, h | .UnitType, _, h | .CharType, _, h
  | .RealType, _, h | .StringType, _, h | .BVType _ _, _, h | .FPType _ _, _, h
  | .RoundingModeType, _, h | .PropType, _, h => by
    simp only [subst_type]; exact ⟨0, by simp [keyDepth], by omega⟩
theorem keysDepth_subst {σ : List Param} {m : Nat}
    (hσ : ∀ p ∈ σ, ∃ e, (match p with | .Param _ u => keyDepth ss cs D u) = some e ∧ e ≤ m) :
    ∀ (ts : List Ty) {d : Nat}, keysDepth ss cs D ts = some d →
      ∃ e, keysDepth ss cs D (subst_types σ ts) = some e ∧ e ≤ d + m
  | [], d, h => by simp only [subst_types]; exact ⟨d, h, by omega⟩
  | t :: ts, d, h => by
    simp only [keysDepth, subst_types] at h ⊢
    obtain ⟨x, y, hx, hy, rfl⟩ := omax_some h
    obtain ⟨a, ha, hal⟩ := keyDepth_subst hσ t hx
    obtain ⟨b, hb, hbl⟩ := keysDepth_subst hσ ts hy
    exact ⟨max a b, by rw [ha, hb]; rfl, by omega⟩
theorem paramsKeyDepth_subst {σ : List Param} {m : Nat}
    (hσ : ∀ p ∈ σ, ∃ e, (match p with | .Param _ u => keyDepth ss cs D u) = some e ∧ e ≤ m) :
    ∀ (ps : List Param) {d : Nat}, paramsKeyDepth ss cs D ps = some d →
      ∃ e, keysDepth ss cs D (subst_params σ ps) = some e ∧ e ≤ d + m
  | [], d, h => by simp only [subst_params]; exact ⟨0, rfl, by omega⟩
  | .Param _ t :: ps, d, h => by
    simp only [paramsKeyDepth, subst_params, keysDepth] at h ⊢
    obtain ⟨x, y, hx, hy, rfl⟩ := omax_some h
    obtain ⟨a, ha, hal⟩ := keyDepth_subst hσ t hx
    obtain ⟨b, hb, hbl⟩ := paramsKeyDepth_subst hσ ps hy
    exact ⟨max a b, by rw [ha, hb]; rfl, by omega⟩
theorem keysDepth_append {ts us : List Ty} {a b : Nat} (ha : keysDepth ss cs D ts = some a)
    (hb : keysDepth ss cs D us = some b) :
    ∃ e, keysDepth ss cs D (append_types ts us) = some e ∧ e ≤ max a b := by
  match ts, ha with
  | [], ha =>
    simp only [keysDepth, Option.some.injEq] at ha
    simp only [append_types]; exact ⟨b, hb, by omega⟩
  | t :: ts, ha =>
    simp only [keysDepth] at ha
    obtain ⟨x, y, hx, hy, rfl⟩ := omax_some ha
    obtain ⟨e, he, hel⟩ := keysDepth_append hy hb
    simp only [append_types, keysDepth, hx, he]
    exact ⟨max x e, rfl, by omega⟩
end

mutual
theorem keyDepth_erase : ∀ (t : Ty) {d : Nat}, keyDepth ss cs D t = some d →
    ∃ e, keyDepth ss cs D (erase t) = some e ∧ e ≤ d
  | .TupleType ts, d, h => by simp only [keyDepth, erase] at h ⊢; exact keysDepth_erase ts h
  | .SetType u, d, h => by simp only [keyDepth, erase] at h ⊢; exact keyDepth_erase u h
  | .MapType u w, d, h => by
    simp only [keyDepth, erase] at h ⊢
    obtain ⟨x, y, hx, hy, rfl⟩ := omax_some h
    obtain ⟨a, ha, hal⟩ := keyDepth_erase u hx
    obtain ⟨b, hb, hbl⟩ := keyDepth_erase w hy
    exact ⟨max a b, by rw [ha, hb]; rfl, by omega⟩
  | .ADTType s ts, d, h => by
    simp only [keyDepth, erase] at h ⊢
    by_cases hn : noCount ss cs s = true
    · simp only [hn, ↓reduceIte] at h ⊢; exact ⟨0, rfl, by omega⟩
    simp only [hn, ↓reduceIte, Bool.false_eq_true] at h ⊢
    cases hs : D s with
    | none => rw [hs] at h; cases h
    | some x =>
      cases hts : keysDepth ss cs D ts with
      | none => rw [hs, hts] at h; cases h
      | some y =>
        rw [hs, hts] at h
        simp only [Option.some.injEq] at h
        obtain ⟨b, hb, hbl⟩ := keysDepth_erase ts hts
        rw [hb]
        exact ⟨x + b, rfl, by omega⟩
  | .RefinementType _ u _, d, h => by simp only [keyDepth, erase] at h ⊢; exact keyDepth_erase u h
  | .SigmaType ps u, d, h => by
    simp only [keyDepth, erase] at h ⊢
    obtain ⟨x, y, hx, hy, rfl⟩ := omax_some h
    obtain ⟨a, ha, hal⟩ := paramsKeyDepth_erase ps hx
    obtain ⟨b, hb, hbl⟩ := keyDepth_erase u hy
    obtain ⟨e, he, hel⟩ := keysDepth_append ha (show keysDepth ss cs D [erase u] = some (max b 0) by
      simp [keysDepth, hb, omax])
    exact ⟨e, he, by omega⟩
  | .PiType ps u, d, h => by simp only [erase]; exact ⟨0, by simp [keyDepth], by omega⟩
  | .FunctionType ts u, d, h => by simp only [erase]; exact ⟨0, by simp [keyDepth], by omega⟩
  | .BagType u, d, h => by simp only [erase]; exact ⟨0, by simp [keyDepth], by omega⟩
  | .IntegerType, _, h | .BooleanType, _, h | .UnitType, _, h | .CharType, _, h
  | .RealType, _, h | .StringType, _, h | .BVType _ _, _, h | .FPType _ _, _, h
  | .RoundingModeType, _, h | .TypeParameter _, _, h | .PropType, _, h => by
    simp only [erase]; exact ⟨_, h, Nat.le_refl _⟩
theorem keysDepth_erase : ∀ (ts : List Ty) {d : Nat}, keysDepth ss cs D ts = some d →
    ∃ e, keysDepth ss cs D (erase_all ts) = some e ∧ e ≤ d
  | [], d, h => by simp only [erase_all]; exact ⟨d, h, by omega⟩
  | t :: ts, d, h => by
    simp only [keysDepth, erase_all] at h ⊢
    obtain ⟨x, y, hx, hy, rfl⟩ := omax_some h
    obtain ⟨a, ha, hal⟩ := keyDepth_erase t hx
    obtain ⟨b, hb, hbl⟩ := keysDepth_erase ts hy
    exact ⟨max a b, by rw [ha, hb]; rfl, by omega⟩
theorem paramsKeyDepth_erase : ∀ (ps : List Param) {d : Nat}, paramsKeyDepth ss cs D ps = some d →
    ∃ e, keysDepth ss cs D (erase_params ps) = some e ∧ e ≤ d
  | [], d, h => by simp only [erase_params]; exact ⟨0, rfl, by omega⟩
  | .Param _ t :: ps, d, h => by
    simp only [paramsKeyDepth, erase_params, keysDepth] at h ⊢
    obtain ⟨x, y, hx, hy, rfl⟩ := omax_some h
    obtain ⟨a, ha, hal⟩ := keyDepth_erase t hx
    obtain ⟨b, hb, hbl⟩ := paramsKeyDepth_erase ps hy
    exact ⟨max a b, by rw [ha, hb]; rfl, by omega⟩
end

theorem keysDepth_mem : ∀ {ts : List Ty} {d : Nat}, keysDepth ss cs D ts = some d →
    ∀ t ∈ ts, ∃ e, keyDepth ss cs D t = some e ∧ e ≤ d
  | [], _, _, t, h => by cases h
  | u :: us, d, h, t, ht => by
    simp only [keysDepth] at h
    obtain ⟨x, y, hx, hy, rfl⟩ := omax_some h
    rcases List.mem_cons.mp ht with rfl | ht
    · exact ⟨x, hx, by omega⟩
    · obtain ⟨e, he, hel⟩ := keysDepth_mem hy t ht
      exact ⟨e, he, by omega⟩

theorem zip_params_depth {m : Nat} : ∀ {xs : List Id} {ts : List Ty}, keysDepth ss cs D ts = some m →
    ∀ p ∈ zip_params xs ts, ∃ e, (match p with | .Param _ u => keyDepth ss cs D u) = some e ∧ e ≤ m
  | [], _, _, p, hp => by simp [zip_params] at hp
  | _ :: _, [], _, p, hp => by simp [zip_params] at hp
  | x :: xs, t :: ts, h, p, hp => by
    simp only [zip_params, List.mem_cons] at hp
    simp only [keysDepth] at h
    obtain ⟨a, b, ha, hb, rfl⟩ := omax_some h
    rcases hp with rfl | hp
    · exact ⟨a, ha, by omega⟩
    · obtain ⟨e, he, hel⟩ := zip_params_depth hb p hp
      exact ⟨e, he, by omega⟩

theorem ctorsDepth_mem {s : Id} {m : Nat} : ∀ {xs : List Constructor},
    ctorsDepth ss cs D s xs = some m → ∀ {i s2 fs}, Constructor.Constructor i s2 fs ∈ xs → s2 = s →
      ∃ e, keysDepth ss cs D (param_types fs) = some e ∧ e ≤ m
  | [], _, _, _, _, hx, _ => by cases hx
  | .Constructor i' s' fs' :: xs, h, i, s2, fs, hx, hs => by
    simp only [ctorsDepth] at h
    rcases List.mem_cons.mp hx with e | hx
    · cases e
      simp only [hs, ↓reduceIte] at h
      obtain ⟨x, y, hx', hy, rfl⟩ := omax_some h
      exact ⟨x, hx', by omega⟩
    · split at h
      · obtain ⟨x, y, hx', hy, rfl⟩ := omax_some h
        obtain ⟨e, he, hel⟩ := ctorsDepth_mem hy hx hs
        exact ⟨e, he, by omega⟩
      · exact ctorsDepth_mem h hx hs

end

/-! ## Above its depth, the count of a type doesn't change -/

theorem sort_of_count {ss : List ADTSort} {cs : List Constructor} {s : Id}
    (h : ¬noCount ss cs s = true) :
    ∃ i tparams inv, lookup_sort ss s = .Ok (.Sort i tparams inv none) := by
  simp only [noCount, Bool.or_eq_true, not_or, Option.isNone_iff_eq_none] at h
  unfold countView at h
  split at h
  · next i tps inv hl => exact ⟨i, tps, inv, hl⟩
  · exact absurd rfl h.1

section
variable {ss : List ADTSort} {cs : List Constructor} {D : Id → Option Nat}

mutual
/-- Above the depth of `t`, `count_upto` counts the values of `t` alike at every depth. -/
theorem count_upto_stable (hD : DepthsOk ss cs D) (c : Int) {k k' : Int} :
    ∀ (t : Ty) {d : Nat}, keyDepth ss cs D t = some d → (d : Int) ≤ k → k ≤ k' →
      count_upto ss cs k' c t = count_upto ss cs k c t
  | .TupleType ts, d, h, hk, hk' => by
    simp only [keyDepth] at h
    rw [count_upto, count_upto]; exact count_product_stable hD c ts h hk hk'
  | .SetType u, d, h, hk, hk' => by
    simp only [keyDepth] at h
    rw [count_upto, count_upto, count_upto_stable hD c u h hk hk']
  | .MapType u w, d, h, hk, hk' => by
    simp only [keyDepth] at h
    obtain ⟨x, y, hx, hy, rfl⟩ := omax_some h
    rw [count_upto, count_upto, count_upto_stable hD c u hx (by omega) hk',
      count_upto_stable hD c w hy (by omega) hk']
  | .ADTType s ts, d, h, hk, hk' => by
    simp only [keyDepth] at h
    by_cases hn : noCount ss cs s = true
    · rw [count_noCount hn, count_noCount hn]
    simp only [hn, ↓reduceIte, Bool.false_eq_true] at h
    obtain ⟨i, tparams, inv, hl⟩ := sort_of_count hn
    rw [count_upto, count_upto, hl]
    simp only
    cases hs : D s with
    | none => rw [hs] at h; cases h
    | some x =>
      cases hts : keysDepth ss cs D ts with
      | none => rw [hs, hts] at h; cases h
      | some y =>
        rw [hs, hts] at h
        simp only [Option.some.injEq] at h
        obtain ⟨m, hm, hml⟩ := hD s x hs
        exact count_ctors_stable hD c s _ cs (m := m + y) (by omega) hk'
          (fun _ s2 fs hx hs2 => by
            obtain ⟨e, he, hel⟩ := ctorsDepth_mem hm hx hs2
            obtain ⟨e', he', hel'⟩ := keysDepth_subst (zip_params_depth hts) _ he
            obtain ⟨e'', he'', hel''⟩ := keysDepth_erase _ he'
            exact ⟨e'', he'', by omega⟩)
  | .IntegerType, _, _, _, _ | .BooleanType, _, _, _, _ | .UnitType, _, _, _, _
  | .CharType, _, _, _, _ | .RealType, _, _, _, _ | .StringType, _, _, _, _
  | .BVType _ _, _, _, _, _ | .FPType _ _, _, _, _, _ | .RoundingModeType, _, _, _, _
  | .TypeParameter _, _, _, _, _ | .BagType _, _, _, _, _ | .FunctionType _ _, _, _, _, _
  | .RefinementType _ _ _, _, _, _, _ | .PropType, _, _, _, _ | .PiType _ _, _, _, _, _
  | .SigmaType _ _, _, _, _, _ => by
    simp [count_upto]
termination_by t => (k.toNat, 2, sizeOf t)

theorem count_product_stable (hD : DepthsOk ss cs D) (c : Int) {k k' : Int} :
    ∀ (ts : List Ty) {d : Nat}, keysDepth ss cs D ts = some d → (d : Int) ≤ k → k ≤ k' →
      count_product ss cs k' c ts = count_product ss cs k c ts
  | [], _, _, _, _ => by rw [count_product, count_product]
  | t :: ts, d, h, hk, hk' => by
    simp only [keysDepth] at h
    obtain ⟨x, y, hx, hy, rfl⟩ := omax_some h
    rw [count_product, count_product, count_upto_stable hD c t hx (by omega) hk',
      count_product_stable hD c ts hy (by omega) hk']
termination_by ts => (k.toNat, 2, sizeOf ts)

/-- Above one more than the depths of the fields of the constructors of `s` among `xs`,
`count_ctors` counts them alike at every depth. -/
theorem count_ctors_stable (hD : DepthsOk ss cs D) (c : Int) {k k' : Int} (s : Id)
    (targs : List Param) : ∀ (xs : List Constructor) {m : Nat}, (m : Int) + 1 ≤ k → k ≤ k' →
      (∀ i s2 fs, Constructor.Constructor i s2 fs ∈ xs → s2 = s →
        ∃ e, keysDepth ss cs D (erase_all (subst_types targs (param_types fs))) = some e ∧ e ≤ m) →
      count_ctors ss cs k' c s targs xs = count_ctors ss cs k c s targs xs
  | [], m, hk, hk', _ => by
    rw [count_ctors.eq_def, count_ctors.eq_def]
    simp only [show ¬k ≤ 0 by omega, show ¬k' ≤ 0 by omega, ↓reduceDIte]
  | .Constructor i s2 fs :: xs, m, hk, hk', hf => by
    rw [count_ctors.eq_def, count_ctors.eq_def (xs := .Constructor i s2 fs :: xs)]
    simp only [show ¬k ≤ 0 by omega, show ¬k' ≤ 0 by omega, ↓reduceDIte]
    rw [count_ctors_stable hD c s targs xs hk hk'
      (fun i' s' fs' hm hs' => hf i' s' fs' (List.mem_cons_of_mem _ hm) hs')]
    by_cases hs : s2 = s
    · simp only [hs, ↓reduceDIte]
      obtain ⟨e, he, hel⟩ := hf i s2 fs List.mem_cons_self hs
      rw [count_product_stable hD c _ he (by omega) (by omega : k - 1 ≤ k' - 1)]
    · simp only [hs, ↓reduceDIte]
termination_by xs => (k.toNat, 1, sizeOf xs)
decreasing_by
  all_goals simp_wf
  all_goals first
    | (apply Prod.Lex.left; omega)
    | (apply Prod.Lex.right; apply Prod.Lex.right; simp; omega)
end

end

/-! ## The iteration of the depths reaches its fixed point -/

/-- The depths `D` and `E` agree on the sorts that `count_upto` may count. -/
def DepthsEq (ss : List ADTSort) (cs : List Constructor) (D E : Id → Option Nat) : Prop :=
  ∀ s, noCount ss cs s = false → D s = E s

section
variable {ss : List ADTSort} {cs : List Constructor} {D E : Id → Option Nat}

mutual
theorem keyDepth_congr (h : DepthsEq ss cs D E) : ∀ t : Ty, keyDepth ss cs D t = keyDepth ss cs E t
  | .TupleType ts => by simp only [keyDepth]; exact keysDepth_congr h ts
  | .SetType u => by simp only [keyDepth]; exact keyDepth_congr h u
  | .MapType u w => by simp only [keyDepth]; rw [keyDepth_congr h u, keyDepth_congr h w]
  | .ADTType s ts => by
    simp only [keyDepth]
    by_cases hn : noCount ss cs s = true
    · simp only [hn, ↓reduceIte]
    · simp only [hn, ↓reduceIte, Bool.false_eq_true]
      rw [h s (by simpa using hn), keysDepth_congr h ts]
  | .RefinementType _ u _ => by simp only [keyDepth]; exact keyDepth_congr h u
  | .SigmaType ps u => by simp only [keyDepth]; rw [paramsKeyDepth_congr h ps, keyDepth_congr h u]
  | .IntegerType | .BooleanType | .UnitType | .CharType | .RealType | .StringType
  | .BVType _ _ | .FPType _ _ | .RoundingModeType | .TypeParameter _ | .BagType _
  | .FunctionType _ _ | .PropType | .PiType _ _ => by simp only [keyDepth]
theorem keysDepth_congr (h : DepthsEq ss cs D E) : ∀ ts : List Ty,
    keysDepth ss cs D ts = keysDepth ss cs E ts
  | [] => rfl
  | t :: ts => by simp only [keysDepth]; rw [keyDepth_congr h t, keysDepth_congr h ts]
theorem paramsKeyDepth_congr (h : DepthsEq ss cs D E) : ∀ ps : List Param,
    paramsKeyDepth ss cs D ps = paramsKeyDepth ss cs E ps
  | [] => rfl
  | .Param _ t :: ps => by simp only [paramsKeyDepth]; rw [keyDepth_congr h t, paramsKeyDepth_congr h ps]
end

theorem ctorsDepth_congr (h : DepthsEq ss cs D E) (s : Id) : ∀ xs : List Constructor,
    ctorsDepth ss cs D s xs = ctorsDepth ss cs E s xs
  | [] => rfl
  | .Constructor _ s2 fs :: xs => by
    simp only [ctorsDepth]; rw [keysDepth_congr h, ctorsDepth_congr h s xs]

theorem stepDepths_congr (h : DepthsEq ss cs D E) (s : Id) :
    stepDepths ss cs D s = stepDepths ss cs E s := by
  simp only [stepDepths, ctorsDepth_congr h]

end

/-- A sort that `count_upto` may count is a sort of the program. -/
theorem mem_of_noCount {ss : List ADTSort} {cs : List Constructor} {s : Id}
    (h : noCount ss cs s = false) : s ∈ sort_ids ss := by
  by_cases hm : s ∈ sort_ids ss
  · exact hm
  · simp [noCount, countView_none hm] at h

/-- The number of the sorts of `ids` that `count_upto` may count and that have a depth in `D`. -/
def definedCount (ss : List ADTSort) (cs : List Constructor) (ids : List Id)
    (D : Id → Option Nat) : Nat :=
  ids.countP fun s => !noCount ss cs s && (D s).isSome

theorem countP_le_of_imp {α : Type} {p q : α → Bool} (h : ∀ a, p a = true → q a = true) :
    ∀ l : List α, l.countP p ≤ l.countP q
  | [] => by simp
  | a :: l => by
    simp only [List.countP_cons]
    have := countP_le_of_imp h l
    by_cases hp : p a = true
    · simp [hp, h a hp]; omega
    · by_cases hq : q a = true <;> simp [hp, hq] <;> omega

theorem countP_eq_imp {α : Type} {p q : α → Bool} (h : ∀ a, p a = true → q a = true) :
    ∀ l : List α, l.countP p = l.countP q → ∀ a ∈ l, q a = true → p a = true
  | [], _, a, ha, _ => by cases ha
  | b :: l, e, a, ha, hq => by
    simp only [List.countP_cons] at e
    have hle := countP_le_of_imp h l
    by_cases hp : p b = true
    · have hq' := h b hp
      simp only [hp, hq', ↓reduceIte] at e
      rcases List.mem_cons.mp ha with rfl | ha
      · exact hp
      · exact countP_eq_imp h l (by omega) a ha hq
    · by_cases hqb : q b = true
      · simp [hp, hqb] at e; omega
      · simp [hp, hqb] at e
        rcases List.mem_cons.mp ha with rfl | ha
        · exact absurd hq hqb
        · exact countP_eq_imp h l e a ha hq

section
variable {ss : List ADTSort} {cs : List Constructor}

theorem definedCount_mono (n : Nat) :
    definedCount ss cs (sort_ids ss) (iterDepths ss cs n) ≤
      definedCount ss cs (sort_ids ss) (iterDepths ss cs (n + 1)) := by
  apply countP_le_of_imp
  intro s h
  simp only [Bool.and_eq_true, Bool.not_eq_true', Option.isSome_iff_exists] at h ⊢
  obtain ⟨hn, d, hd⟩ := h
  exact ⟨hn, d, iterDepths_succ ss cs n s d hd⟩

theorem definedCount_le (n : Nat) :
    definedCount ss cs (sort_ids ss) (iterDepths ss cs n) ≤ ss.length := by
  have : (sort_ids ss).length = ss.length := by
    induction ss with
    | nil => rfl
    | cons a ss ih => obtain ⟨_, _, _, _⟩ := a; simp [sort_ids, ih]
  rw [← this]; exact List.countP_le_length

/-- Where an iteration defines no new depth, the depths don't change anymore. -/
theorem iterDepths_stuck {n : Nat}
    (h : definedCount ss cs (sort_ids ss) (iterDepths ss cs n) =
      definedCount ss cs (sort_ids ss) (iterDepths ss cs (n + 1))) :
    ∀ m, DepthsEq ss cs (iterDepths ss cs n) (iterDepths ss cs (n + m)) := by
  have h1 : DepthsEq ss cs (iterDepths ss cs n) (iterDepths ss cs (n + 1)) := by
    intro s hn
    cases hd : iterDepths ss cs n s with
    | some d => exact (iterDepths_succ ss cs n s d hd).symm
    | none =>
      cases hd' : iterDepths ss cs (n + 1) s with
      | none => rfl
      | some d' =>
        have := countP_eq_imp (p := fun s => !noCount ss cs s && (iterDepths ss cs n s).isSome)
          (q := fun s => !noCount ss cs s && (iterDepths ss cs (n + 1) s).isSome)
          (fun a ha => by
            simp only [Bool.and_eq_true, Bool.not_eq_true', Option.isSome_iff_exists] at ha ⊢
            obtain ⟨hn, d, hd⟩ := ha
            exact ⟨hn, d, iterDepths_succ ss cs n a d hd⟩)
          _ h s (mem_of_noCount hn) (by simp [hn, hd'])
        simp [hd] at this
  intro m
  induction m with
  | zero => intro s _; rfl
  | succ m ih =>
    intro s hn
    rw [ih s hn]
    -- both are one more step after depths that agree
    have e : ∀ j, DepthsEq ss cs (iterDepths ss cs (n + j)) (iterDepths ss cs (n + j + 1)) := by
      intro j
      induction j with
      | zero => exact h1
      | succ j ihj =>
        intro s' hs'
        show stepDepths ss cs (iterDepths ss cs (n + j)) s' =
          stepDepths ss cs (iterDepths ss cs (n + j + 1)) s'
        exact stepDepths_congr ihj s'
    exact e m s hn

/-- After as many iterations as there are sorts and one more, the depths are those of every later
iteration. -/
theorem sortDepths_fixed (m : Nat) (hm : ss.length + 1 ≤ m) :
    DepthsEq ss cs (sortDepths ss cs) (iterDepths ss cs m) := by
  -- some iteration up to the number of sorts defines no new depth
  have : ∃ n, n ≤ ss.length ∧ definedCount ss cs (sort_ids ss) (iterDepths ss cs n) =
      definedCount ss cs (sort_ids ss) (iterDepths ss cs (n + 1)) := by
    apply Classical.byContradiction
    intro hne
    simp only [not_exists, not_and] at hne
    have grow : ∀ n, n ≤ ss.length + 1 → n ≤ definedCount ss cs (sort_ids ss) (iterDepths ss cs n) := by
      intro n
      induction n with
      | zero => intro _; omega
      | succ n ih =>
        intro hn
        have h1 := ih (by omega)
        have h2 := definedCount_mono (ss := ss) (cs := cs) n
        have h3 := hne n (by omega)
        omega
    have := grow (ss.length + 1) (Nat.le_refl _)
    have := definedCount_le (ss := ss) (cs := cs) (ss.length + 1)
    omega
  obtain ⟨n, hn, he⟩ := this
  have h1 := iterDepths_stuck he (ss.length + 1 - n)
  have h2 := iterDepths_stuck he (m - n)
  intro s hs
  unfold sortDepths
  rw [show ss.length + 1 = n + (ss.length + 1 - n) by omega, ← h1 s hs,
    show m = n + (m - n) by omega, ← h2 s hs]

end

/-! ## The count of the values of a type, at a depth that is always deep enough -/

/-- The number of values of `t`, up to `c`, counted at its depth (`keyDepth`, from `sortDepths`);
`none` where `t` has no depth, as it holds a sort that reaches itself through its fields. -/
def boundedCount (ss : List ADTSort) (cs : List Constructor) (c : Int) (t : Ty) : Option Int :=
  match keyDepth ss cs (sortDepths ss cs) t with
  | some d => count_upto ss cs d c t
  | none => none

/-- `boundedCount` is the count of `count_upto` at every depth above that of the type. -/
theorem boundedCount_eq {ss : List ADTSort} {cs : List Constructor} {c : Int} {t : Ty} {d : Nat}
    (h : keyDepth ss cs (sortDepths ss cs) t = some d) {k : Int} (hk : (d : Int) ≤ k) :
    boundedCount ss cs c t = count_upto ss cs k c t := by
  simp only [boundedCount, h]
  exact (count_upto_stable (sortDepths_ok ss cs) c t h (Int.le_refl _) hk).symm

end Inox.Semantics
