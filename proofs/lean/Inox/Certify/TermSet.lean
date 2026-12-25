/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Std.Data.HashMap
public import Std.Data.HashMap.Lemmas
public import Inox.Terms
import all Cpc.SmtEval
import all Cpc.SmtModelDefs

@[expose] public section

/-!
# Lists of terms without duplicates

The clauses of a query are about the distinct subterms of its steps, which hold many terms again, and
a comparison of two terms goes through the datatypes that their constructors and selectors declare.
`distinctTerms` is `List.eraseDups` of terms, which compiled code computes with the hash of each term
(`Inox.smtHash`), so that it compares terms with the same hash only.
-/

namespace Inox.Certify

open SmtEval Smtm

section
variable {α : Type} [BEq α] [LawfulBEq α]

/-- `List.eraseDups` by the hash `h`: `m` has the elements of `out`, by their hashes. -/
def distinctBy (h : α → UInt64) : List α → Std.HashMap UInt64 (List α) → List α → List α
  | [], _, out => out.reverse
  | a :: as, m, out =>
    let k := h a
    let b := m.getD k []
    if b.contains a then distinctBy h as m out else distinctBy h as (m.insert k (a :: b)) (a :: out)

theorem distinctBy_eq (h : α → UInt64) : ∀ (as : List α) (m : Std.HashMap UInt64 (List α)) (out : List α),
    (∀ a, a ∈ m.getD (h a) [] ↔ a ∈ out) → distinctBy h as m out = List.eraseDupsBy.loop (· == ·) as out
  | [], _, _, _ => rfl
  | a :: as, m, out, hm => by
    have e : (m.getD (h a) []).contains a = out.any (a == ·) := by
      rw [Bool.eq_iff_iff, List.contains_iff_mem, hm, List.any_eq_true]
      exact ⟨fun ha => ⟨a, ha, beq_self_eq_true a⟩, fun ⟨b, hb, he⟩ => eq_of_beq he ▸ hb⟩
    simp only [distinctBy, List.eraseDupsBy.loop, e]
    cases out.any (a == ·) with
    | true => exact distinctBy_eq h as m out hm
    | false =>
      refine distinctBy_eq h as _ _ fun b => ?_
      rw [Std.HashMap.getD_insert]
      split
      · next hk =>
        rw [eq_of_beq hk, List.mem_cons, List.mem_cons, hm]
      · next hk =>
        rw [hm, List.mem_cons]
        exact ⟨.inr, fun hb => hb.resolve_left fun he => hk (by rw [he]; exact beq_self_eq_true _)⟩

end

/-- The terms of `ts`, each once. -/
def distinctTerms (ts : List SmtTerm) : List SmtTerm := ts.eraseDups

/-- `distinctTerms`, by a hash of each term. -/
def distinctTermsFast (ts : List SmtTerm) : List SmtTerm := @distinctBy _ smtBEq smtHash ts ∅ []

@[csimp] theorem distinctTerms_eq_fast : @distinctTerms = @distinctTermsFast := by
  funext ts
  have e : (fun a b => @BEq.beq SmtTerm smtBEq a b) = fun a b => a == b := by
    funext a b
    rw [Bool.eq_iff_iff, smtBEq_iff, beq_iff_eq]
  have h := @distinctBy_eq _ smtBEq smtBEq_lawful smtHash ts ∅ [] fun a => by simp
  rw [e] at h
  exact h.symm

@[simp] theorem mem_distinctTerms {ts : List SmtTerm} {t : SmtTerm} : t ∈ distinctTerms ts ↔ t ∈ ts :=
  List.mem_eraseDups

end Inox.Certify
