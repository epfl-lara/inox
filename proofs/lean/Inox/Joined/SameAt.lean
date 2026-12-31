/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.SimpHoles
public import Inox.Joined.PerSelf
import all Inox.FEval
import all Inox.Semantics

@[expose] public section

/-!
# Function values of one class, by classes of their results

Function values are of one class where, for each list of arguments, they have the results at these of two
function values of one class (`csame_of_at`): the two may depend on the arguments, as the closures of a
lambda in environments that hold values computed from these do.
-/

namespace Inox.Joined

set_option linter.unusedSectionVars false
open Inox.Semantics Inox.Bridge

variable [Inox.Bridge.FunTyping] [ByResults]
variable {O : Oracle} {P : Program} [KeepsAdmitted O P]

/-- **Function values with the results, at each list of arguments, of two function values of one class are
of one class** (`DeepTy`). -/
theorem csame_of_at (hO : O.Sound) (hTW : O.TypingWF P) {Ts : List Ty} {U : Ty} (hU : DeepTy P U)
    {f g : Value} (hf : SelfT O P (.FunctionType Ts U) f) (hg : SelfT O P (.FunctionType Ts U) g)
    (h : ∀ xs, SelfTs O P Ts xs → ∃ f' g' N, CSame O P (.FunctionType Ts U) f' g' ∧
      ∀ {W : Oracle}, World O P W → ∀ n, N ≤ n → apply W P true n f xs = apply W P true n f' xs ∧
        apply W P true n g xs = apply W P true n g' xs) :
    CSame O P (.FunctionType Ts U) f g := by
  have up : ∀ {W : Oracle}, World O P W → ∀ {a : Value} {xs : List Value} {n m : Int} {x : Value}, n ≤ m →
      apply W P true n a xs = .Ok x → apply W P true m a xs = .Ok x := fun hW _ _ _ _ _ hn h => by
    obtain ⟨qa, rfl⟩ := world_answers hW
    exact ((evalOk_withAnswers (P := P) hO qa).apply hn _ _).ok h
  by_cases on : ByResults.on
  · rw [csame_iff_per on hO hTW]
    have pf := hf.per on
    have pg := hg.per on
    refine perT_fn_intro pf.1 (perT_fn pf).1 (perT_fn pg).1 fun xs ys hxy => ?_
    have hys : SelfTs O P Ts ys := (show CVals O P Ts ys from
      ⟨perL_tcvl (perL_right hxy), fun _ => perL_right hxy⟩).selfTs
    obtain ⟨f', g', N, hfg, he⟩ := h ys hys
    obtain ⟨h1, h2⟩ := csame_apply_fun hO hTW hys hfg
    obtain ⟨r1, r2, r3⟩ := (perT_fn pf).2.2 xs ys hxy
    refine ⟨r1, fun n r hr => ?_, fun m s hs => ?_⟩
    · obtain ⟨m, s, hs, hrs⟩ := r2 n r hr
      obtain ⟨k, t, ht, hst⟩ := h1 (max m N) s
        ((he world_self _ (le_max_right _ _)).1 ▸ up world_self (le_max_left m N) hs)
      exact ⟨max k N, t, (he world_self _ (le_max_right _ _)).2.trans (up world_self (le_max_left k N) ht), perT_trans _ _ _ _ hrs ((csame_iff_per on hO hTW).1 hst)⟩
    · obtain ⟨k, t, ht, hst⟩ := h2 (max m N) s
        ((he world_self _ (le_max_right _ _)).2 ▸ up world_self (le_max_left m N) hs)
      obtain ⟨n, r, hr, hrt⟩ := r3 (max k N) t
        ((he world_self _ (le_max_right _ _)).1.trans (up world_self (le_max_left k N) ht))
      exact ⟨n, r, hr, perT_trans _ _ _ _ hrt ((csame_iff_per on hO hTW).1 hst)⟩
  refine csame_of_sameD hO hTW hU hf hg fun n => ?_
  cases n with
  | zero => trivial
  | succ n =>
    refine .inr ⟨by simp [foI, foTy], fun W w xs hx => ?_⟩
    obtain ⟨f', g', N, hfg, he⟩ := h xs ⟨hx, fun on' => (on on').elim⟩
    have h := csame_apply_at hO hTW on w hx hfg
    refine ⟨fun r ⟨m, hr⟩ => ?_, fun r ⟨m, hr⟩ => ?_⟩
    · obtain ⟨r', ⟨k, hr'⟩, hrr⟩ := h.1 r ⟨max m N, (he w _ (le_max_right _ _)).1 ▸ up w (le_max_left m N) hr⟩
      exact ⟨r', ⟨max k N, (he w _ (le_max_right _ _)).2.trans (up w (le_max_left k N) hr')⟩, sameD_of_csame hO hTW on n hU hrr⟩
    · obtain ⟨r', ⟨k, hr'⟩, hrr⟩ := h.2 r ⟨max m N, (he w _ (le_max_right _ _)).2 ▸ up w (le_max_left m N) hr⟩
      exact ⟨r', ⟨max k N, (he w _ (le_max_right _ _)).1.trans (up w (le_max_left k N) hr')⟩, sameD_of_csame hO hTW on n hU hrr⟩

end Inox.Joined
