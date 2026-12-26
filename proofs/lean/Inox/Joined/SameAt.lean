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

/-- Function values of one class have the same results of a first-order type, with every oracle of
`World`. -/
theorem csame_resTo (hO : O.Sound) (hTW : O.TypingWF P) (off : ¬ByResults.on) {Ts : List Ty}
    {U : Ty} (hU : FoTy P U) {f g : Value} (h : CSame O P (.FunctionType Ts U) f g) :
    ResTo (World O P) O P Ts f g ∧ ResTo (World O P) O P Ts g f := by
  induction h with
  | symm _ ih => exact ⟨ih.2, ih.1⟩
  | trans _ _ ih1 ih2 =>
    refine ⟨fun W w xs hx n r hr => ?_, fun W w xs hx n r hr => ?_⟩
    · obtain ⟨m, s, hs, e⟩ := ih1.1 W w xs hx n r hr
      obtain ⟨k, t, ht, e'⟩ := ih2.1 W w xs hx m s hs
      exact ⟨k, t, ht, e.trans e'⟩
    · obtain ⟨m, s, hs, e⟩ := ih2.2 W w xs hx n r hr
      obtain ⟨k, t, ht, e'⟩ := ih1.2 W w xs hx m s hs
      exact ⟨k, t, ht, e.trans e'⟩
  | @step a b h =>
    have key : ∀ {f g : Value}, CStep O P (.FunctionType Ts U) f g → ResTo (World O P) O P Ts f g := by
      intro f g h W w xs hx n r hr
      have hrun := runs_world hO hTW w
      rcases h.2.2 with h' | h'
      · cases h' with
        | per on _ => exact (off on).elim
        | tr l hl h1 h2 =>
          have := hl.1
          have hxl := (tcvla_iff.1 hx).imp fun _ _ => this.asks
          obtain ⟨m, b, hb, hab⟩ := tr_apply_allR w hrun (hl.ok world_self) h1 (tcvl_tr hx) hxl hxl hr
          exact ⟨m, b, hb, tr_fo hab hU⟩
      · obtain ⟨b, hb, hab⟩ := apply_equiv hO hTW w h' hr
        have := KeepsAdmitted.world (O := O) w
        exact ⟨n, b, hb, canonD_ev (foVal_of_tcv (tcva_apply
          (fun _ => tcva_eval_at hrun.rest hrun.mono _) h.1.1 hx hr) hU) hab⟩
    exact ⟨key h, key (stepW_symm h)⟩

/-- **Function values with the results, at each list of arguments, of two function values of one class are
of one class** (`ResOk`). -/
theorem csame_of_at (hO : O.Sound) (hTW : O.TypingWF P) {Ts : List Ty} {U : Ty} (hU : ResOk O P Ts U)
    {f g : Value} (hf : SelfT O P (.FunctionType Ts U) f) (hg : SelfT O P (.FunctionType Ts U) g)
    (h : ∀ xs, SelfTs O P Ts xs → ∃ f' g', CSame O P (.FunctionType Ts U) f' g' ∧
      ∀ {W : Oracle}, World O P W → ∀ n, apply W P true n f xs = apply W P true n f' xs ∧
        apply W P true n g xs = apply W P true n g' xs) :
    CSame O P (.FunctionType Ts U) f g := by
  by_cases on : ByResults.on
  · rw [csame_iff_per on hO hTW]
    have pf := hf.per on
    have pg := hg.per on
    refine perT_fn_intro pf.1 (perT_fn pf).1 (perT_fn pg).1 fun xs ys hxy => ?_
    have hys : SelfTs O P Ts ys := (show CVals O P Ts ys from
      ⟨perL_tcvl (perL_right hxy), fun _ => perL_right hxy⟩).selfTs
    obtain ⟨f', g', hfg, he⟩ := h ys hys
    obtain ⟨h1, h2⟩ := csame_apply_fun hO hTW hys hfg
    obtain ⟨r1, r2, r3⟩ := (perT_fn pf).2.2 xs ys hxy
    refine ⟨r1, fun n r hr => ?_, fun m s hs => ?_⟩
    · obtain ⟨m, s, hs, hrs⟩ := r2 n r hr
      rw [(he world_self m).1] at hs
      obtain ⟨k, t, ht, hst⟩ := h1 m s hs
      rw [← (he world_self k).2] at ht
      exact ⟨k, t, ht, perT_trans _ _ _ _ hrs ((csame_iff_per on hO hTW).1 hst)⟩
    · rw [(he world_self m).2] at hs
      obtain ⟨k, t, ht, hst⟩ := h2 m s hs
      rw [← (he world_self k).1] at ht
      obtain ⟨n, r, hr, hrt⟩ := r3 k t ht
      exact ⟨n, r, hr, perT_trans _ _ _ _ hrt ((csame_iff_per on hO hTW).1 hst)⟩
  have hself : ∀ {xs}, TCVL O P Ts xs → SelfTs O P Ts xs := fun h => ⟨h, fun on' => (on on').elim⟩
  rcases hU with hU | ⟨hEC, hE, hT⟩
  · refine csame_of_same hO hTW hU.1 hU.2 hf hg (fun W w xs hx n r hr => ?_) fun W w xs hx n r hr => ?_
    · obtain ⟨f', g', hfg, he⟩ := h xs (hself hx)
      rw [(he w n).1] at hr
      obtain ⟨m, s, hs, e⟩ := (csame_resTo hO hTW on hU.1 hfg).1 W w xs hx n r hr
      exact ⟨m, s, (he w m).2.trans hs, e⟩
    · obtain ⟨f', g', hfg, he⟩ := h xs (hself hx)
      rw [(he w n).2] at hr
      obtain ⟨m, s, hs, e⟩ := (csame_resTo hO hTW on hU.1 hfg).2 W w xs hx n r hr
      exact ⟨m, s, (he w m).1.trans hs, e⟩
  · have vf := hf.val
    have vg := hg.val
    refine (ext_iff_csame hO hTW hEC hE hT vf vg).1 ?_
    cases hT with
    | fo hT =>
      obtain ⟨ps, b, e, rfl⟩ := tcv_closure vf.1
      exact absurd (fo_no_closure hT (tcv_valTy vf.1)) (by simp [contains_function])
    | adt G hT hG =>
      obtain ⟨_, _, h, -⟩ := hG hT
      cases h
    | fn hTs hU =>
      rw [ext_fn hO hEC hE hTs vf.1 vg.1]
      intro xs hx
      obtain ⟨f', g', hfg, he⟩ := h xs hx.selfTs
      obtain ⟨h1, h2⟩ := csame_apply_fun hO hTW hx.selfTs hfg
      by_cases hx' : ∃ a, Has O P f xs a
      · obtain ⟨a, n, ha⟩ := hx'
        have ha' := ha
        rw [(he world_self n).1] at ha
        obtain ⟨m, c, hc, hac⟩ := h1 n a ha
        rw [← (he world_self m).2] at hc
        exact .inr ⟨a, c, ⟨n, ha'⟩, ⟨m, hc⟩, ext_of_csame hO hTW hEC hE hU.extIn hac⟩
      · refine .inl ⟨fun a ha => hx' ⟨a, ha⟩, fun a ⟨n, ha⟩ => ?_⟩
        rw [(he world_self n).2] at ha
        obtain ⟨m, c, hc, -⟩ := h2 n a ha
        rw [← (he world_self m).1] at hc
        exact hx' ⟨c, m, hc⟩

end Inox.Joined
