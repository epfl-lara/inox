/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.SameDeep
public import Inox.Joined.ExtTy
import all Inox.FEval
import all Inox.Semantics

@[expose] public section

/-!
# Arguments where function values of two classes differ

Function values that have results of one class at each list of arguments are of one class
(`csame_of_args`), whether or not the program compares functions, and whatever they capture and call. So
two of different classes that have values at every argument differ at one (`differ_args_has`). Where the
classes go by results, these may have no value at some arguments (`csame_of_same_results`): two of different classes
have an argument where one alone has a value, or both have values of different classes (`differ_args_results`).
-/

namespace Inox.Joined

open Inox.Semantics Inox.Bridge

variable [ByResults]
variable {O : Oracle} {P : Program}

variable [KeepsAdmitted O P]

/-- Where the classes go by results, function values that have results of one class at the same lists of arguments,
and no value at the others, are of one class. -/
theorem csame_of_same_results (on : ByResults.on) (hO : O.Sound) (hTW : O.TypingWF P) {Ts : List Ty} {U : Ty}
    {f g : Value} (hf : SelfT O P (.FunctionType Ts U) f) (hg : SelfT O P (.FunctionType Ts U) g)
    (h : ∀ xs, SelfTs O P Ts xs → (∀ a, Has O P f xs a → ∃ c, Has O P g xs c ∧ CSame O P U a c) ∧
      ∀ c, Has O P g xs c → ∃ a, Has O P f xs a ∧ CSame O P U a c) :
    CSame O P (.FunctionType Ts U) f g := by
  rw [csame_iff_per on hO hTW]
  have pf := hf.per on
  have pg := hg.per on
  refine perT_fn_intro pf.1 (perT_fn pf).1 (perT_fn pg).1 fun xs ys hxy => ?_
  have hys : SelfTs O P Ts ys := (show CVals O P Ts ys from
    ⟨perL_tcvl (perL_right hxy), fun _ => perL_right hxy⟩).selfTs
  obtain ⟨h1, h2⟩ := h ys hys
  obtain ⟨r1, r2, r3⟩ := (perT_fn pf).2.2 xs ys hxy
  refine ⟨r1, fun n r hr => ?_, fun m s hs => ?_⟩
  · obtain ⟨m, s, hs, hrs⟩ := r2 n r hr
    obtain ⟨c, ⟨k, hc⟩, hac⟩ := h1 s ⟨m, hs⟩
    exact ⟨k, c, hc, perT_trans _ _ _ _ hrs ((csame_iff_per on hO hTW).1 hac)⟩
  · obtain ⟨a, ⟨k, ha⟩, hac⟩ := h2 s ⟨m, hs⟩
    obtain ⟨n, r, hr, hra⟩ := r3 k a ha
    exact ⟨n, r, hr, perT_trans _ _ _ _ hra ((csame_iff_per on hO hTW).1 hac)⟩

/-- **Function values that have results of one class at each list of arguments are of one class**
(`DeepTy`). -/
theorem csame_of_args (hO : O.Sound) (hTW : O.TypingWF P) {Ts : List Ty} {U : Ty} (hU : DeepTy P U)
    {f g : Value} (hf : SelfT O P (.FunctionType Ts U) f) (hg : SelfT O P (.FunctionType Ts U) g)
    (h : ∀ xs, SelfTs O P Ts xs → ∃ a c, Has O P f xs a ∧ Has O P g xs c ∧ CSame O P U a c) :
    CSame O P (.FunctionType Ts U) f g := by
  have uniq : ∀ (W : Oracle), World O P W → ∀ {f : Value} {xs : List Value} {a b : Value},
      Has O P f xs a → Has W P f xs b → a = b := fun W hW _ _ _ _ ⟨n, ha⟩ ⟨m, hb⟩ => by
    have ha := apply_world hTW hW ha
    obtain ⟨qa, rfl⟩ : ∃ qa, W = O.withAnswers qa := by
      rcases hW with h | ⟨-, qa, -, h⟩
      · exact ⟨O.answer, h⟩
      · exact ⟨qa, h⟩
    have h1 := ((evalOk_withAnswers (P := P) hO qa).apply (le_max_left n m) _ _).ok ha
    rw [((evalOk_withAnswers (P := P) hO qa).apply (le_max_right n m) _ _).ok hb] at h1
    cases h1; rfl
  by_cases on : ByResults.on
  · refine csame_of_same_results on hO hTW hf hg fun xs hxs => ?_
    obtain ⟨a, c, ha, hc, hac⟩ := h xs hxs
    exact ⟨fun r hr => ⟨c, hc, uniq O world_self ha hr ▸ hac⟩, fun r hr => ⟨a, ha, uniq O world_self hc hr ▸ hac⟩⟩
  refine csame_of_sameD hO hTW hU hf hg fun n => ?_
  cases n with
  | zero => trivial
  | succ n =>
    refine .inr ⟨by simp [foI, foTy], fun W w xs hx => ?_⟩
    obtain ⟨a, c, ha, hc, hac⟩ := h xs ⟨hx, fun on' => (on on').elim⟩
    have hs := sameD_of_csame hO hTW on n hU hac
    have ha' : Has W P f xs a := ⟨ha.choose, apply_world hTW w ha.choose_spec⟩
    have hc' : Has W P g xs c := ⟨hc.choose, apply_world hTW w hc.choose_spec⟩
    exact ⟨fun r hr => ⟨c, hc', uniq W w ha hr ▸ hs⟩, fun r hr => ⟨a, ha', uniq W w hc hr ▸ hs⟩⟩

/-- Function values of two classes that have values at every argument have results of two classes at some. -/
theorem differ_args_has (hO : O.Sound) (hTW : O.TypingWF P) {Ts : List Ty} {U : Ty} (hU : DeepTy P U)
    {f g : Value} (hf : SelfT O P (.FunctionType Ts U) f) (hg : SelfT O P (.FunctionType Ts U) g)
    (h : ∀ xs, SelfTs O P Ts xs → (∃ a, Has O P f xs a) ∧ ∃ c, Has O P g xs c)
    (hn : ¬CSame O P (.FunctionType Ts U) f g) :
    ∃ xs a c, SelfTs O P Ts xs ∧ Has O P f xs a ∧ Has O P g xs c ∧ ¬CSame O P U a c := by
  by_contra hx
  refine hn (csame_of_args hO hTW hU hf hg fun xs hxs => ?_)
  obtain ⟨⟨a, ha⟩, c, hc⟩ := h xs hxs
  exact ⟨a, c, ha, hc, by_contra fun hac => hx ⟨xs, a, c, hxs, ha, hc, hac⟩⟩

/-- Where the classes go by results, function values of two classes have a list of arguments where one has a
value and the other has none, or where both have values, of two classes. -/
theorem differ_args_results (on : ByResults.on) (hO : O.Sound) (hTW : O.TypingWF P) {Ts : List Ty} {U : Ty}
    {f g : Value} (hf : SelfT O P (.FunctionType Ts U) f) (hg : SelfT O P (.FunctionType Ts U) g)
    (hn : ¬CSame O P (.FunctionType Ts U) f g) :
    ∃ xs, SelfTs O P Ts xs ∧ (((∃ a, Has O P f xs a) ∧ ∀ c, ¬Has O P g xs c) ∨
      ((∀ a, ¬Has O P f xs a) ∧ ∃ c, Has O P g xs c) ∨
      ∃ a c, Has O P f xs a ∧ Has O P g xs c ∧ ¬CSame O P U a c) := by
  by_contra hx
  refine hn (csame_of_same_results on hO hTW hf hg fun xs hxs => ⟨fun a ha => ?_, fun c hc => ?_⟩)
  · by_cases h : ∃ c, Has O P g xs c
    · exact h.imp fun c hc => ⟨hc, by_contra fun hac => hx ⟨xs, hxs, .inr (.inr ⟨a, c, ha, hc, hac⟩)⟩⟩
    · exact (hx ⟨xs, hxs, .inl ⟨⟨a, ha⟩, fun c hc => h ⟨c, hc⟩⟩⟩).elim
  · by_cases h : ∃ a, Has O P f xs a
    · exact h.imp fun a ha => ⟨ha, by_contra fun hac => hx ⟨xs, hxs, .inr (.inr ⟨a, c, ha, hc, hac⟩)⟩⟩
    · exact (hx ⟨xs, hxs, .inr (.inl ⟨fun a ha => h ⟨a, ha⟩, c, hc⟩)⟩).elim

end Inox.Joined
