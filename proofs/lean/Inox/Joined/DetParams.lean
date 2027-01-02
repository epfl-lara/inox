/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.SettledTyping
import all Inox.Semantics

@[expose] public section


/-!
# Parameters whose typings are determined

Under total functions, a closure of a dependent type of function values terminates on the arguments
of the erased types of its parameters where the typing of every value at the type of each parameter
is determined, the same in every environment of variables (`DetAt`, which `FnTyErase.lean` reads).
This holds of the types without refinements of `settledTy`,
of data of sorts whose fields and invariants read no answers, refined fields and recursive sorts
included (`detAt_settled`): a typing at such a type is determined `true` where it isn't determined
`false` (`settled_type`), and so of the types of `detParamTy`, which the check of the program finds
(`detAt_detParamTy`).
-/

namespace Inox.Joined

open Inox.Semantics

variable {O : Oracle} {P : Program}

/-- Whatever the variables of an environment without types, the typing of every value at `T` is
determined, and `T` has no refinements. -/
def DetAt (O : Oracle) (P : Program) (T : Ty) : Prop :=
  erase T = T ∧ ∀ (E : List Binding) (v : Value), ∃ β, O.DetC QEquiv.SQ (.has_type P (.Env [] E) v T) β

/-- A typing at a type of `settledTy` is determined, `true` or `false`. -/
theorem detC_of_settled (hT : O.Answered) {ok : Expr → Bool} {S : List Id}
    (hP : SettledProg O P ok S) {E : Env} (hE : SettledEnv ok S (env_types E)) {T : Ty}
    (hs : settledTy ok S T = true) (v : Value) :
    ∃ β, O.DetC QEquiv.SQ (.has_type P E v T) β := by
  by_cases h : openAns O (.has_type P E v T) = true
  · exact ⟨true, settled_type hT hP hE hs h⟩
  · refine ⟨false, ?_⟩
    simp only [openAns, decide_eq_true_eq, Classical.not_not] at h
    exact h

/-- The types of `settledTy` without refinements are of `DetAt`. -/
theorem detAt_settled (hT : O.Answered) {ok : Expr → Bool} {S : List Id}
    (hP : SettledProg O P ok S) {T : Ty} (hs : settledTy ok S T = true) (he : erase T = T) :
    DetAt O P T :=
  ⟨he, fun _ v => detC_of_settled hT hP (E := .Env [] _) .nil hs v⟩

/-! ## The check of the program -/

section
variable {fs : List FunDef} {cs : List Constructor} {ss : List ADTSort} {is : List Interpretation}
  {eqs : FunctionEquality} {ft : FunctionTypes}

/-- The functions of `qaFnsOk` are of `QaProg`. -/
theorem qaProg_of_qaFnsOk {L : List Id} (h : qaFnsOk fs ss L = true) :
    Inox.QaFree.QaProg (L.contains ·) (.Program fs cs ss is eqs ft) := by
  simp only [qaFnsOk, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨hb, hs⟩, hbi⟩ := h
  refine ⟨fun f g tps ps pts r b hf hl => ?_, fun s s' tps i eq hl => ⟨?_, ?_⟩⟩
  · have := hb f (by simpa using hf)
    simpa only [qaBody, hl] using this
  · have := hs _ (Inox.QaFree.lookup_sort_mem hl)
    simpa using this
  · exact List.all_eq_true.1 (by simpa only [allInvsBool] using hbi) i (lookup_sort_inv hl)

/-- **The check of the program gives settled types**: the predicates and the sorts of `detData`
are of `SettledProg`. -/
theorem settledProg_detData (hO : O.Sound) (hT : O.Answered) (P : Program) :
    SettledProg O P (detData P).1 (detData P).2 := by
  obtain ⟨fs, cs, ss, is, eqs, ft⟩ := P
  simp only [detData]
  split
  · rename_i h
    simp only [Bool.and_eq_true] at h
    have hq := h.1
    have hB : allInvsBool fs ss = true := by
      simp only [qaFnsOk, Bool.and_eq_true] at hq; exact hq.2
    exact settledProg_ok hO hT (qaProg_of_qaFnsOk hq) hB h.2
  · exact ⟨fun _ _ _ _ h => by simp at h, fun h => by simp at h, fun _ _ _ _ _ h => by simp at h⟩

/-- The types of `detParamTy` are of `DetAt`. -/
theorem detAt_detParamTy (hO : O.Sound) (hT : O.Answered) {P : Program} {T : Ty}
    (h : detParamTy P T = true) : DetAt O P T := by
  simp only [detParamTy, Bool.and_eq_true] at h
  exact detAt_settled hT (settledProg_detData hO hT P) h.1 (Inox.tyBeq_eq _ _ h.2)

end

end Inox.Joined
