/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Lowered.TypingOf
public import Inox.Bridge.SetBinders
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
# Sets and maps without duplicates

Every SMT value of a sort of sets or maps is that of a set or a map without duplicates
(`dedupTr`), which the program of the query types where it types the elements (`set_typedAs`,
`map_typedAs`).
-/

namespace Inox.Joined

open Inox.Semantics Inox.Bridge

/-- The list `xs` without the elements whose values of `f` come earlier. -/
noncomputable def dedupTr {α β : Type} (f : α → β) : List α → List α
  | [] => []
  | x :: xs => open Classical in x :: (dedupTr f xs).filter (fun y => !decide (f y = f x))

theorem dedupTr_sub {α β : Type} (f : α → β) :
    ∀ {xs : List α} {y : α}, y ∈ dedupTr f xs → y ∈ xs
  | [], _, h => by simp [dedupTr] at h
  | x :: xs, y, h => by
    simp only [dedupTr, List.mem_cons, List.mem_filter] at h
    rcases h with rfl | ⟨h, -⟩
    · exact .head _
    · exact .tail _ (dedupTr_sub f h)

theorem dedupTr_cover {α β : Type} (f : α → β) :
    ∀ {xs : List α} {x : α}, x ∈ xs → ∃ y ∈ dedupTr f xs, f y = f x
  | x :: xs, z, h => by
    classical
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨z, by simp [dedupTr], rfl⟩
    · by_cases hz : f z = f x
      · exact ⟨x, by simp [dedupTr], hz.symm⟩
      · obtain ⟨y, hy, he⟩ := dedupTr_cover f h
        refine ⟨y, ?_, he⟩
        simp only [dedupTr, List.mem_cons, List.mem_filter]
        exact .inr ⟨hy, by simp [he, hz]⟩

theorem dedupTr_nodup {α β : Type} (f : α → β) :
    ∀ xs : List α, ((dedupTr f xs).map f).Nodup
  | [] => by simp [dedupTr]
  | x :: xs => by
    classical
    simp only [dedupTr, List.map_cons, List.nodup_cons, List.mem_map, List.mem_filter]
    refine ⟨?_, ?_⟩
    · rintro ⟨y, ⟨-, hy⟩, he⟩
      simp [he] at hy
    · exact (dedupTr_nodup f xs).sublist (List.Sublist.map _ List.filter_sublist)

variable [FunTyping] [FunCodes]

omit [FunTyping] in
theorem getE_filter {D : List Data} {d k : Value} {p : MapEntry → Bool}
    (hp : ∀ e, trV D (entKey e) = trV D k → p e = true) :
    ∀ es : List MapEntry, getE D d k (es.filter p) = getE D d k es
  | [] => rfl
  | e :: es => by
    have ih := getE_filter (d := d) hp es
    by_cases hk : trV D (entKey e) = trV D k
    · simp only [List.filter_cons, hp e hk, ↓reduceIte, getE, hk]
    · by_cases he : p e = true
      · simp only [List.filter_cons, he, ↓reduceIte, getE, hk, ih]
      · simp only [List.filter_cons, he, Bool.false_eq_true, ↓reduceIte, getE, hk, ih]

omit [FunTyping] in
/-- The entries of keys that come earlier don't change the values of a map. -/
theorem getE_dedup {D : List Data} {d k : Value} : ∀ es : List MapEntry,
    getE D d k (dedupTr (fun e => trV D (entKey e)) es) = getE D d k es
  | [] => rfl
  | e :: es => by
    by_cases he : trV D (entKey e) = trV D k
    · simp only [dedupTr, getE, he, ↓reduceIte]
    · simp only [dedupTr, getE, he, ↓reduceIte]
      rw [getE_filter (fun e' h => by simpa using fun h' => he (h'.symm.trans h)), getE_dedup es]

end Inox.Joined
