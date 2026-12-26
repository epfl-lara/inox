/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Certify.CaseClauses
public import Inox.Certify.PartClauses
import all Cpc.Logos
import all Cpc.LogosTerm
import all Cpc.Parser
import all Cpc.SmtEval
import all Cpc.SmtModelDefs
import all Cpc.SmtValueOrder
import all Logos.Parser.Core
import all Logos.Parser.Datatypes
import all Logos.Sexp
import all Inox.Semantics

@[expose] public section
/-!
# What clauses say under the tests of items

The clauses of a field of a variable, or of an element of a set, hold under tests: that the value on the way
is of a constructor, or that the set has elements (`itemClauses`). `testedCases` gives what the clauses say
of the terms of the steps in each of the branches (`caseClauses`) where such tests hold, under these tests.
-/

namespace Inox.Certify

open Eo SmtEval Smtm Inox.Fresh Inox.Extend Inox.Model Inox.Semantics Inox.Bridge

/-- The hypotheses of the clause `t` that aren't among `U` or trivial. -/
def hypsOf (U : List SmtTerm) : SmtTerm → List SmtTerm
  | .imp h c => if heldBy U h then hypsOf U c else h :: hypsOf U c
  | _ => []

/-- The tests of the items of the clauses `Q`: the hypotheses of the clauses which state that a term is its
own class, where these aren't among `U`. -/
def itemTests (U Q : List SmtTerm) : List (List SmtTerm) :=
  (Q.filterMap fun c => match conclOf c with
    | .eq t (.Apply _ t') => if t = t' then match hypsOf U c with
      | [] => none
      | hs => some hs
      else none
    | _ => none).eraseDups

/-- The clauses of `caseClauses` where the tests of an item of `Q` hold too (`itemTests`), under these tests. -/
def testedCases (norm : SmtTerm → SmtTerm) (T U Q C : List SmtTerm) : List SmtTerm :=
  let ts := itemTests U Q
  if ts.isEmpty then [] else
    let base := caseClauses norm T U Q C
    ts.flatMap fun hs => ((caseClauses norm T (hs ++ U) Q C).filter fun c =>
      (match c with | .eq _ _ => true | _ => false) && !base.contains c).map (impsOf hs)

/-- The hypotheses of a clause that has a Boolean value have ones. -/
theorem hypsOf_bool {M : SmtModel} {U : List SmtTerm} : ∀ {t : SmtTerm} {b : Bool},
    __smtx_model_eval M t = .Boolean b → ∀ h ∈ hypsOf U t, ∃ b, __smtx_model_eval M h = .Boolean b := by
  intro t
  fun_induction hypsOf U t with
  | case3 => intro _ _ _ h; cases h
  | case1 h c _ ih | case2 h c _ ih =>
    intro b hb
    have hb : __smtx_model_eval_imp (__smtx_model_eval M h) (__smtx_model_eval M c) = .Boolean b := hb
    obtain ⟨x, hx⟩ : ∃ x, __smtx_model_eval M h = .Boolean x := by
      cases hh : __smtx_model_eval M h <;>
        first | exact ⟨_, rfl⟩ | (rw [hh] at hb; simp [__smtx_model_eval_imp, __smtx_model_eval_or, __smtx_model_eval_not] at hb)
    obtain ⟨y, hy⟩ : ∃ y, __smtx_model_eval M c = .Boolean y := by
      cases hc : __smtx_model_eval M c <;>
        first | exact ⟨_, rfl⟩ | (rw [hx, hc] at hb; simp [__smtx_model_eval_imp, __smtx_model_eval_or, __smtx_model_eval_not] at hb)
    first
    | exact ih hy
    | exact List.forall_mem_cons.mpr ⟨⟨x, hx⟩, ih hy⟩

/-- **The clauses of `testedCases` hold** where those of `Q`, the equations `C` and the terms `U` do. -/
theorem testedCases_true (hty : LogosTyping) {M : SmtModel} (hw : model_wf M) {norm : SmtTerm → SmtTerm}
    (hn : ∀ t, __smtx_model_eval M (norm t) = __smtx_model_eval M t) {T U Q C : List SmtTerm}
    (hU : ∀ u ∈ U, __smtx_model_eval M u = .Boolean true)
    (hQ : ∀ u ∈ Q, __smtx_model_eval M u = .Boolean true)
    (hC : ∀ u ∈ C, __smtx_model_eval M u = .Boolean true) :
    ∀ c ∈ testedCases norm T U Q C, __smtx_model_eval M c = .Boolean true := by
  intro c hc
  unfold testedCases at hc
  dsimp only at hc
  split at hc
  · cases hc
  obtain ⟨hs, hhs, hc⟩ := List.mem_flatMap.mp hc
  obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hc
  obtain ⟨hg, he⟩ := List.mem_filter.mp hg
  have hb : ∀ h ∈ hs, ∃ b, __smtx_model_eval M h = .Boolean b := by
    obtain ⟨q, hq, hh⟩ := List.mem_filterMap.mp (List.mem_eraseDups.mp hhs)
    split at hh
    · split at hh
      · split at hh
        · cases hh
        · cases hh; exact hypsOf_bool (hQ q hq)
      · cases hh
    · cases hh
  refine (impsOf_holds ?_ hb).2 fun h =>
    caseClauses_true hty hw hn (fun u hu => (List.mem_append.mp hu).elim (h u) (hU u)) hQ hC g hg
  split at he
  · simp only [__smtx_model_eval]
    exact eval_eq_bool _ _
  · cases he

end Inox.Certify
