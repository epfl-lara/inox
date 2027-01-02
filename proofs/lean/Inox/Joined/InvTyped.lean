/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.TypedOfTcva
public import Inox.QaFree
public import Inox.Unguarded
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
# Invariants that evaluation finds to hold

Construction calls the invariant of a sort with the answers to the assumptions that it reads.
Without the guard, evaluation reads no answers, and finds the invariant to hold too
(`invOk_of_construct`), whatever the answers were. Where the invariants of a program read no
answers (`qaFree`), Inox then finds that the invariant holds (`InvOk.holds`), so that data with
such invariants has its type if its fields do.
-/

namespace Inox.Joined

open Inox.Semantics Inox.Bridge Inox.QaFree

/-- The invariant of the sort `s`, if it has one, holds of the data `v` of the type arguments `tps`,
as evaluation without the guard finds, for some type arguments that are `tps` without their
refinements: those that the data was constructed with. -/
def InvOk (O : Oracle) (P : Program) (s : Id) (tps : List Ty) (v : Value) : Prop :=
  ∀ n tparams f eqf, lookup_sort (pSs P) s = .Ok (.Sort n tparams (some f) eqf) →
    ∃ us m, erase_all us = tps ∧ call O P false m f us [] [v] = .Ok (.BoolV true)

/-- The invariant of the sort `s` gives the values that it gives with type arguments that are `tps`
without their refinements with `tps` too. -/
def InvErased (O : Oracle) (P : Program) (s : Id) (tps : List Ty) : Prop :=
  ∀ n tparams f eqf, lookup_sort (pSs P) s = .Ok (.Sort n tparams (some f) eqf) →
    ∀ us, erase_all us = tps → ∀ m v r, call O P false m f us [] [v] = .Ok r →
      call O P false m f tps [] [v] = .Ok r

/-- Sorts without type parameters are of `InvErased`. -/
theorem invErased_nil {O : Oracle} {P : Program} {s : Id} : InvErased O P s [] :=
  fun _ _ _ _ _ us he _ _ _ h => by
    cases us with
    | nil => exact h
    | cons => simp [erase_all] at he

/-- The invariant holds of equivalent data alike. -/
theorem InvOk.ev {O : Oracle} {P : Program} (hR : O.Respects) {s : Id} {tps : List Ty} {v w : Value}
    (hv : equiv_value v w = true) (h : InvOk O P s tps v) : InvOk O P s tps w := by
  intro n tparams f eqf hs
  obtain ⟨us, m, he, hm⟩ := h _ _ _ _ hs
  refine ⟨us, m, he, ?_⟩
  have := Inox.Equivalent.call_respects (P := P) (gd := false) hR m f us [] (vs := [v]) (ws := [w])
    (by simp [hv])
  rw [hm] at this
  revert this
  cases call O P false m f us [] [w] with
  | Ok r => cases r <;> simp [equiv_result, equiv_value]
  | _ => simp [equiv_result]

section
variable {O : Oracle} {P : Program} {qa : Question → Bool}

/-- A value of a guarded call, with any answers, is the value of the call without the guard. -/
theorem call_false_of_with {n : Int} {f : Id} {tps : List Ty} {tenv : List TypeBinding}
    {vs : List Value} {r : Value} (h : call_with O qa P true n f tps tenv vs = .Ok r) :
    call O P false n f tps tenv vs = .Ok r := by
  have hq : ∀ P env p, (fun _ => true : Question → Bool) (.assumption_holds P env p) = true :=
    fun _ _ _ => rfl
  have h1 : call_with O (fun _ => true) P true n f tps tenv vs = .Ok r := 
    call_with_mono (fun _ => eval_with_mono_k (fun _ _ _ => rfl) _ _ (Nat.le_refl _)) f tps tenv vs _ h
  rw [← call_with_ft (fun _ => eval_with_false_true (hq P) _)] at h1
  rw [← call_with_answer', call_with_congr' (qa' := fun _ => true) (fun h => Bool.noConfusion h)]
  exact h1

/-- A call that reads no answers has the same value with the guard, whatever the answers. -/
theorem call_with_of_false {F : Id → Bool} (hO : O.Sound) (hP : QaProg F P) {n : Int} {f : Id}
    (hf : F f = true) {tps : List Ty} {tenv : List TypeBinding} {vs : List Value} {r : Value}
    (h : call O P false n f tps tenv vs = .Ok r) :
    call_with O qa P true n f tps tenv vs = .Ok r := by
  rw [← call_with_answer', call_with_congr' (qa' := fun _ => true) (fun h => Bool.noConfusion h),
    call_with_ft (fun _ => eval_with_false_true (fun _ _ => rfl) _)] at h
  exact (le_call_qf hP (Int.le_refl n) (fun _ e env he =>
    eval_qaFree hO hP (Int.le_refl _) env he) f hf tps tenv vs).ok h

/-- The invariant holds of data that evaluation constructs with any answers, where the invariant
gives a boolean. -/
theorem invOk_of_construct {n : Int} {env : Env} {c s : Id} {c' : Id}
    {fs : List Param} {tps : List Ty} {xs : List Value} {w : Value}
    (hc : lookup_ctor (pCs P) c = .Ok (.Constructor c' s fs))
    (hB : ∀ k tparams f eqf, lookup_sort (pSs P) s = .Ok (.Sort k tparams (some f) eqf) →
      ∀ r, call_with O qa P true n f tps (env_types env)
        [.ADTV c (erase_all (O.resolve_all (env_types env) tps)) xs] = .Ok r → ∀ e E, r ≠ .PropV e E)
    (h : construct_with O qa P true n env c tps xs = .Ok w) :
    ∀ k tparams f eqf, lookup_sort (pSs P) s = .Ok (.Sort k tparams (some f) eqf) →
      call O P false n f tps (env_types env)
        [.ADTV c (erase_all (O.resolve_all (env_types env) tps)) xs] = .Ok (.BoolV true) := by
  intro k tparams f eqf hs
  cases P with
  | Program fns cs ss is eqs ft =>
    replace hB := hB k tparams f eqf hs
    simp only [pCs, pSs] at hc hs
    simp only [construct_with, hc, hs] at h
    split at h
    · rename_i r hr
      split at h
      · exact call_false_of_with hr
      · exact absurd rfl (hB _ hr _ _)
      · cases h
    · cases h
    · cases h

/-- Inox finds that an invariant holds, with any answers that agree with determination, where it
holds without the guard and the invariants of the program read no answers. -/
theorem InvOk.holds (hO : O.Sound) (hT : O.Answered) {F : Id → Bool} (hP : QaProg F P) {s : Id}
    {tps : List Ty} {v : Value} (h : InvOk O P s tps v) (hE : InvErased O P s tps) {k : Id} {tparams : List Id} {f : Id}
    {eqf : Option Id} (hs : lookup_sort (pSs P) s = .Ok (.Sort k tparams (some f) eqf)) :
    O.DetC QEquiv.SQ (.invariant_holds P f tps [] v) true := by
  obtain ⟨us, m, he, hm⟩ := h _ _ _ _ hs
  replace hm := hE _ _ _ _ hs us he m v _ hm
  have hf : F f = true := by
    cases P with | Program => exact (hP.2 _ _ _ _ _ hs).1
  refine hT.step fun qa _ => ?_
  simp only [Oracle.rhsWith, decide_eq_true_eq]
  exact ⟨m, .BoolV true, by simp [call_with_of_false hO hP hf hm, value_holds_with]⟩

/-- Data whose fields have types without refinements is as `Ask.typed` asks, where its invariant
holds without the guard and the invariants of the program read no answers. -/
theorem InvOk.adtAsk (hO : O.Sound) (hT : O.Answered) {F : Id → Bool} (hP : QaProg F P) {s c : Id}
    {tps : List Ty} {xs : List Value} (h : InvOk O P s tps (.ADTV c tps xs))
    (hE : InvErased O P s tps)
    (hF : ∀ c' fs, lookup_ctor (pCs P) c = .Ok (.Constructor c' s fs) →
      Quotient.simpleA (param_types fs) = true) : AdtAsk O P s tps c xs :=
  fun _ _ _ _ _ _ hc hs => ⟨.inl (hF _ _ hc), fun f hf => by subst hf; exact h.holds hO hT hP hE hs⟩

/-- Data that Inox finds to have its invariant, with any answers, has it without the guard, where the
invariant gives a boolean. -/
theorem invOk_of_holds {n : Int} {f : Id} {tps : List Ty} {v r : Value}
    (h : call_with O qa P true n f tps [] [v] = .Ok r) (hr : value_holds_with O qa P r = true)
    (hB : ∀ e E, r ≠ .PropV e E) : call O P false n f tps [] [v] = .Ok (.BoolV true) := by
  cases r with
  | BoolV b => simp only [value_holds_with] at hr; subst hr; exact call_false_of_with h
  | PropV e E => exact absurd rfl (hB e E)
  | _ => simp [value_holds_with] at hr

end
end Inox.Joined
