/- Copyright 2009-2026 EPFL, Lausanne -/
module

-- SPDX-License-Identifier: Apache-2.0
public import Inox.EncodesCheck
public import Inox.SortArgs
import all Cpc.Logos
import all Cpc.LogosTerm
import all Cpc.Parser
import all Cpc.SmtEval
import all Cpc.SmtValueOrder
import all Logos.Parser.Core
import all Logos.Parser.Datatypes
import all Logos.Sexp
import all Inox.Semantics

@[expose] public section


/-!
# The check of the sorts at type arguments with refinements

The sorts of a signature that may be used at type arguments with refinements, or that hold functions, are those without
an invariant whose fields are of their type parameters, of types without type parameters, of such sorts, or tuples of
these (`FieldSorts`). `fieldSort` computes the type parameters of these sorts, the largest set of sorts that have
fields of each other.
-/

namespace Inox.BagInput

open Inox.Semantics Inox.Bags Inox.Typing Inox.Encoded Inox.Local Inox.Input

mutual
/-- Whether the type `t` of the kind `k` is one of a field of a sort of the type parameters `tps` (`FieldTy`), with the
sorts `D` and their type parameters. -/
def fieldTyCheck (N : Names) (pos : Ty → Kind → Bool) (D : Id → Option (List Id)) (tps : List Id) : Ty → Kind → Bool
  | .TypeParameter a, .param i => tps.contains a && i == tps.idxOf a
  | .TupleType ts, .tuple ks => fieldTysCheck N pos D tps ts ks
  | .ADTType s ts, .app s' ks => s' == s && fieldTysCheck N pos D tps ts ks && match D s with
    | some tps' => ts.length == tps'.length
    | none => false
  | t, k => closedField N t k && pos t k

/-- `fieldTyCheck` of the types of a list. -/
def fieldTysCheck (N : Names) (pos : Ty → Kind → Bool) (D : Id → Option (List Id)) (tps : List Id) :
    List Ty → List Kind → Bool
  | [], [] => true
  | t :: ts, k :: ks => fieldTyCheck N pos D tps t k && fieldTysCheck N pos D tps ts ks
  | _, _ => false
end

mutual
theorem fieldTyCheck_sound {N : Names} {pos : Ty → Kind → Bool} {D : Id → Option (List Id)} {tps : List Id} :
    ∀ (t : Ty) {k : Kind}, fieldTyCheck N pos D tps t k = true →
      FieldTy (fun t k => closedField N t k = true ∧ pos t k = true) (fun s tps => D s = some tps) tps t k
  | t, k, h => by
    unfold fieldTyCheck at h
    split at h
    · simp only [Bool.and_eq_true, List.contains_iff_mem, beq_iff_eq] at h
      rw [h.2]
      exact .param h.1
    · next ts ks => exact fieldTysCheck_sound ts h
    · next s ts s' ks =>
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨⟨rfl, h1⟩, h2⟩ := h
      split at h2
      · next tps' hs => exact .sort hs (by simpa using h2) (fieldTysCheck_sound ts h1)
      · cases h2
    · simp only [Bool.and_eq_true] at h
      exact .base h
theorem fieldTysCheck_sound {N : Names} {pos : Ty → Kind → Bool} {D : Id → Option (List Id)} {tps : List Id} :
    ∀ (ts : List Ty) {ks : List Kind}, fieldTysCheck N pos D tps ts ks = true →
      FieldTy (fun t k => closedField N t k = true ∧ pos t k = true) (fun s tps => D s = some tps) tps (.TupleType ts)
        (.tuple ks)
  | [], [], _ => .tupleNil
  | t :: ts, k :: ks, h => by
    simp only [fieldTysCheck, Bool.and_eq_true] at h
    exact .tupleCons (fieldTyCheck_sound t h.1) (fieldTysCheck_sound ts h.2)
  | [], _ :: _, h | _ :: _, [], h => by simp [fieldTysCheck] at h
end

/-- Whether the sort `s` of the signature is one of `FieldSorts`, whose fields may be of the sorts `D`. -/
def fieldSortCheck (S : CSig) (N : Names) (pos : Ty → Kind → Bool) (D : Id → Option (List Id)) (s : Id) : Bool :=
  match S.sorts.lookup s with
  | some (tps, ctors) => (S.invs.lookup s).isNone && s != N.wbag && ctors.all fun (c, ps) =>
      match S.pctors.lookup c with
      | some (s', fs) => s' == s && fieldTysCheck N pos D tps (param_types ps) (fs.map (·.2))
      | none => false
  | none => false

/-- The type parameters of the sort `s`, where it is one of `l`. -/
def fieldSortOf (S : CSig) (l : List Id) (s : Id) : Option (List Id) :=
  if l.contains s then (S.sorts.lookup s).map (·.1) else none

/-- The sorts of `l` whose fields are of the sorts that are left, removing the others `n` times, and none where some
other is left. -/
def fieldSortsIn (S : CSig) (N : Names) (pos : Ty → Kind → Bool) : Nat → List Id → List Id
  | 0, _ => []
  | n + 1, l =>
    let l' := l.filter (fieldSortCheck S N pos (fieldSortOf S l))
    if l'.length == l.length then l else fieldSortsIn S N pos n l'

/-- The type parameters of the sort `s`, where it may be used at type arguments with refinements. -/
def fieldSort (S : CSig) (N : Names) (pos : Ty → Kind → Bool) : Id → Option (List Id) :=
  fieldSortOf S (fieldSortsIn S N pos (S.sorts.length + 1) (S.sorts.map (·.1)))

theorem fieldSortsIn_sound {S : CSig} {N : Names} {pos : Ty → Kind → Bool} : ∀ (n : Nat) (l : List Id),
    ∀ s ∈ fieldSortsIn S N pos n l, fieldSortCheck S N pos (fieldSortOf S (fieldSortsIn S N pos n l)) s = true
  | 0, _ => fun _ h => by simp [fieldSortsIn] at h
  | n + 1, l => by
    unfold fieldSortsIn
    simp only
    split
    · next h =>
      intro s hs
      have e := List.filter_eq_self.1 ((List.filter_sublist (p := fieldSortCheck S N pos (fieldSortOf S l))).eq_of_length
        (by simpa using h))
      exact e s hs
    · exact fieldSortsIn_sound n _

theorem fieldSort_sound {S : CSig} {N : Names} {pos : Ty → Kind → Bool} :
    FieldSorts S.sig N (fun t k => closedField N t k = true ∧ pos t k = true)
      (fun s tps => fieldSort S N pos s = some tps) := by
  intro s tps h
  have h' := h
  unfold fieldSort fieldSortOf at h'
  split at h'
  · next hs =>
    have c := fieldSortsIn_sound _ _ s (by simpa using hs)
    unfold fieldSortCheck at c
    split at c
    · next tps' ctors hd =>
      rw [hd] at h'
      cases h'
      simp only [Bool.and_eq_true, Option.isNone_iff_eq_none, List.all_eq_true, bne_iff_ne] at c
      obtain ⟨⟨hi, hw⟩, hc⟩ := c
      refine ⟨ctors, hd, hi, hw, fun c ps hm => ?_⟩
      have h := hc (c, ps) hm
      simp only at h
      split at h
      · next s' fs hf =>
        simp only [Bool.and_eq_true, beq_iff_eq] at h
        obtain ⟨rfl, h⟩ := h
        refine ⟨fs, hf, ?_⟩
        clear hm hf
        induction ps generalizing fs with
        | nil => cases fs with
          | nil => exact .nil
          | cons _ _ => simp [param_types, fieldTysCheck] at h
        | cons p ps ih =>
          obtain ⟨x, F⟩ := p
          cases fs with
          | nil => simp [param_types, fieldTysCheck] at h
          | cons f fs =>
            simp only [param_types, List.map_cons, fieldTysCheck, Bool.and_eq_true] at h
            exact .cons (fieldTyCheck_sound _ h.1) (ih fs h.2)
      · cases h
    · cases c
  · cases h'

end Inox.BagInput
