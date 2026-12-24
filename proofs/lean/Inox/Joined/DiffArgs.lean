/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.ExtFo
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
# Arguments where two function values differ

Two function values of a type of `extTy` that aren't extensionally equal differ at some arguments
of the types of their parameters: at these, one of them has no value and the other has one, or
both have values that aren't extensionally equal (`differ_args`), so that these are of different
classes at the type of the results (`differ_args_partial`).
-/

namespace Inox.Joined

open Inox.Semantics Inox.Bridge Inox.Classes

variable {O : Oracle} {P : Program} {br : ByResults}

/-- Type-checked function values that aren't extensionally equal, whose parameters are of types that
the semantics gives exactly the values of type-checked closures, differ at such arguments: one of
them has no value there and the other has one, or both have values that aren't extensionally
equal. -/
theorem differ_args (hO : O.Sound) (hEC : O.ExtCoherent) (hE : IsExt P) {Ts : List Ty} {U : Ty}
    (hTs : ArgsVal O P Ts) {f g : Value} (hf : CVal O P (.FunctionType Ts U) f)
    (hg : CVal O P (.FunctionType Ts U) g) (hfg : O.ext_equal P f g = false) :
    ∃ xs, CVals O P Ts xs ∧
      ¬(((∀ a, ¬Has O P f xs a) ∧ ∀ c, ¬Has O P g xs c) ∨
        ∃ a c, Has O P f xs a ∧ Has O P g xs c ∧ O.ext_equal P a c = true) := by
  have h := mt (ext_fn hO hEC hE hTs hf.1 hg.1).2 (by simp [hfg])
  simp only [not_forall] at h
  obtain ⟨xs, hxs, hn⟩ := h
  exact ⟨xs, hxs, hn⟩

/-- At first-order types, values that aren't extensionally equal are ones that the equality of the
semantics finds distinct. -/
theorem value_eq_of_ext_false (hO : O.Sound) (hEC : O.ExtCoherent) {U : Ty} (hU : FoTy P U)
    {a c : Value} (ha : TCV O P U a) (hc : TCV O P U c) (h : O.ext_equal P a c = false) (n : Int) :
    O.value_eq P n a c = .Ok false := by
  rw [value_eq_canonD hO.toSoundRest hU (tcv_valTy ha) (tcv_valTy hc)]
  simp only [Result.Ok.injEq, decide_eq_false_iff_not]
  intro hd
  rw [(ext_fo hO hEC hU ha hc).2 hd] at h; cases h

/-- At first-order types, values that the equality of the semantics finds equal, or doesn't compare,
are of one class. -/
theorem csame_of_value_eq (hO : O.Sound) (hTW : O.TypingWF P) (hEC : O.ExtCoherent) (hE : IsExt P)
    {U : Ty} (hU : FoTy P U) {a c : Value} (ha : CVal O P U a) (hc : CVal O P U c) {n : Int}
    (h : O.value_eq P n a c ≠ .Ok false) : CSame O P U a c := by
  refine (ext_iff_csame hO hTW hEC hE (.fo hU) ha hc).1 ?_
  cases he : O.ext_equal P a c
  · exact absurd (value_eq_of_ext_false hO hEC hU ha.1 hc.1 he n) h
  · rfl

/-- The applications of `f` and `g` to `xs` differ, functions being partial: one of them has a
value and the other has none, or both have values of different classes at the type `U` of the
results. -/
def PDiff [ByResults] (O : Oracle) (P : Program) (U : Ty) (f g : Value) (xs : List Value) : Prop :=
  ((∃ a, Has O P f xs a) ∧ ∀ c, ¬Has O P g xs c) ∨
  ((∀ a, ¬Has O P f xs a) ∧ ∃ c, Has O P g xs c) ∨
  ∃ a c, Has O P f xs a ∧ Has O P g xs c ∧ CVal O P U a ∧ CVal O P U c ∧ ¬CSame O P U a c

/-- `PDiff`, where, if `tot`, both applications have values. -/
def WDiff [ByResults] (O : Oracle) (P : Program) (U : Ty) (tot : Bool) (f g : Value) (xs : List Value) : Prop :=
  PDiff O P U f g xs ∧ (tot = true →
    ∃ a c, Has O P f xs a ∧ Has O P g xs c ∧ CVal O P U a ∧ CVal O P U c ∧ ¬CSame O P U a c)

theorem PDiff.wdiff [ByResults] {O : Oracle} {P : Program} {U : Ty} {tot : Bool} {f g : Value} {xs : List Value}
    (h : PDiff O P U f g xs) (hv : tot = true → (∃ a, Has O P f xs a) ∧ ∃ c, Has O P g xs c) :
    WDiff O P U tot f g xs := by
  refine ⟨h, fun ht => ?_⟩
  obtain ⟨⟨a, ha⟩, c, hc⟩ := hv ht
  rcases h with ⟨-, h⟩ | ⟨h, -⟩ | h
  · exact absurd hc (h c)
  · exact absurd ha (h a)
  · exact h

/-- Type-checked function values that aren't extensionally equal, of results of a type of `ExtT`,
differ at some arguments of type-checked closures (`PDiff`), whether or not they have values
everywhere. -/
theorem differ_args_partial (hO : O.Sound) (hTW : O.TypingWF P) (hEC : O.ExtCoherent)
    (hE : IsExt P) {Ts : List Ty} {U : Ty} (hTs : ArgsVal O P Ts) (hU : ExtT O P U)
    {f g : Value} (hf : CVal O P (.FunctionType Ts U) f) (hg : CVal O P (.FunctionType Ts U) g)
    (hfg : O.ext_equal P f g = false) :
    ∃ xs, CVals O P Ts xs ∧ PDiff O P U f g xs := by
  obtain ⟨xs, hxs, hn⟩ := differ_args hO hEC hE hTs hf hg hfg
  refine ⟨xs, hxs, ?_⟩
  by_cases hA : ∃ a, Has O P f xs a
  · by_cases hC : ∃ c, Has O P g xs c
    · obtain ⟨a, ha⟩ := hA
      obtain ⟨c, hc⟩ := hC
      have va := has_val hO hTW hf hxs ha
      have vc := has_val hO hTW hg hxs hc
      exact .inr (.inr ⟨a, c, ha, hc, va, vc, fun h =>
        hn (.inr ⟨a, c, ha, hc, (ext_iff_csame hO hTW hEC hE hU va vc).2 h⟩)⟩)
    · exact .inl ⟨hA, fun c hc => hC ⟨c, hc⟩⟩
  · by_cases hC : ∃ c, Has O P g xs c
    · exact .inr (.inl ⟨fun a ha => hA ⟨a, ha⟩, hC⟩)
    · exact absurd (.inl ⟨fun a ha => hA ⟨a, ha⟩, fun c hc => hC ⟨c, hc⟩⟩) hn

end Inox.Joined
