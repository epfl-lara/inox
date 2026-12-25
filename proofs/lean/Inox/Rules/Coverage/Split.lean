/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Extend
import all Cpc.Logos
import all Cpc.LogosTerm
import all Cpc.SmtEval
import all Cpc.SmtModelDefs

/-!
# Guarded equations and conjunctions, by their parts

A fact `(=> g (= a b))` of Booleans holds where `(=> g a)` and `(=> g b)` do, and `(=> g (and a b))`
where `(=> g a)` and `(=> g b)` do. The template of the typing of a value of a datatype states the
typing of the value as the conjunction of the typings of its fields under the guard of the
constructor, `(=> b!0 (= e!1 (and tp!0 tp!1)))`, where each part holds under the guard by its own
lemma: the typing `e!1` of the value, and those `tp!i` of the fields, as the typing unrolling defines
them. `splitB base n` accepts the facts whose parts `base` accepts, down to `n` levels, and
`splitB_sound` lifts the soundness of `base` to them.
-/

@[expose] public section

namespace Inox.Rules.Coverage

open Eo SmtEval Smtm Inox.Extend

/-- The facts that `base` accepts, and the guarded equations and conjunctions of Booleans whose parts
under the guard `splitB` accepts, `n` levels down. -/
def splitB (base : Term → Bool) : Nat → Term → Bool
  | 0, t => base t
  | n + 1, t => base t || match t with
    | .Apply (.Apply (.UOp .imp) g) (.Apply (.Apply (.UOp .eq) a) b)
    | .Apply (.Apply (.UOp .imp) g) (.Apply (.Apply (.UOp .and) a) b) =>
      decide (__smtx_typeof (__eo_to_smt g) = .Bool) && decide (__smtx_typeof (__eo_to_smt a) = .Bool) &&
        decide (__smtx_typeof (__eo_to_smt b) = .Bool) &&
        splitB base n (mkImp g a) && splitB base n (mkImp g b)
    | _ => false

/-- `splitB` accepts more facts where `base` does. -/
theorem splitB_mono {base base' : Term → Bool} (hb : ∀ t, base t = true → base' t = true) :
    ∀ (n : Nat) (t : Term), splitB base n t = true → splitB base' n t = true
  | 0, t, h => hb t h
  | n + 1, t, h => by
    have ih := splitB_mono hb n
    simp only [splitB, Bool.or_eq_true] at h ⊢
    refine h.imp (hb t) fun h => ?_
    split at h
    · simp only [Bool.and_eq_true] at h ⊢
      exact ⟨⟨h.1.1, ih _ h.1.2⟩, ih _ h.2⟩
    · simp only [Bool.and_eq_true] at h ⊢
      exact ⟨⟨h.1.1, ih _ h.1.2⟩, ih _ h.2⟩
    · cases h

theorem eval_bool_of_typeof (hty : LogosTyping) {M : SmtModel} (hw : model_wf M) {t : SmtTerm}
    (h : __smtx_typeof t = .Bool) : ∃ b, __smtx_model_eval M t = .Boolean b :=
  hty.2 _ ((hty.1 M t hw (by rw [h]; exact nofun)).1.trans h)

/-- What `splitB` accepts holds, where what `base` accepts does. -/
theorem splitB_sound (hty : LogosTyping) {Good : SmtModel → Prop} {assums : List Term}
    {base : Term → Bool} (hbase : ∀ t, base t = true → Holds Good assums t) :
    ∀ (n : Nat) (t : Term), splitB base n t = true → Holds Good assums t
  | 0, t, h => hbase t h
  | n + 1, t, h => by
    simp only [splitB, Bool.or_eq_true] at h
    rcases h with h | h
    · exact hbase t h
    intro M hM hsat
    split at h
    all_goals try (simp at h; done)
    all_goals
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨⟨⟨hg, ha⟩, hb⟩, h1⟩, h2⟩ := h
      have e1 := splitB_sound hty hbase n _ h1 M hM hsat
      have e2 := splitB_sound hty hbase n _ h2 M hM hsat
      simp only [mkImp, __eo_to_smt] at e1 e2 ⊢
      obtain ⟨bg, hbg⟩ := eval_bool_of_typeof hty hsat.1 hg
      obtain ⟨ba, hba⟩ := eval_bool_of_typeof hty hsat.1 ha
      obtain ⟨bb, hbb⟩ := eval_bool_of_typeof hty hsat.1 hb
      simp only [__smtx_model_eval, hbg, hba, hbb] at e1 e2 ⊢
      cases bg <;> cases ba <;> cases bb <;> first | rfl | exact absurd e1 (by decide) | exact absurd e2 (by decide)

end Inox.Rules.Coverage
