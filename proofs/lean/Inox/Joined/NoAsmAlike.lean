/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.TypedClosures
public import Inox.Joined.InterpAgree
public import Inox.Joined.LamsMono
import all Inox.Semantics

@[expose] public section

/-!
# Programs that assume nothing

What a program assumes holds alike of equal function values where its code assumes nothing (`asmsAlike_of_none`).
-/

namespace Inox.Joined

open Inox.Semantics

theorem not_assumed_of_asmsOk {p e : Expr} (h : Assumed p e) : ¬AsmsOk (fun _ => False) e := by
  induction h with
  | here => intro h; unfold AsmsOk at h; exact h.1
  | kid ha _ ih => exact fun h => ih (asmsOk_kid h ha)
  | letA _ ih => intro h; unfold AsmsOk at h; exact ih h.1
  | letB _ ih => intro h; unfold AsmsOk at h; exact ih h.2
  | lam _ ih => intro h; unfold AsmsOk at h; exact ih h

/-- **What a program assumes holds alike of equal function values** where its functions and interpretations assume nothing. -/
theorem asmsAlike_of_none {O : Oracle} {P : Program} (h : ∀ p, ¬ProgAssumes P p) : AsmsAlike O P where
  asms := by
    intro q _ A Ws L ht _ _ _ hA GT _ σ Γ p tys vs1 vs2 _ _ _ _ _ _ ha hv _ _
    obtain rfl := askOf_withAnswers.1 hA
    obtain ⟨p0, _, _, _, hp, _⟩ := ((ht.asms ha L rfl).resolve_left (by simp [hv])).resolve_left not_asksNoClo_admitted
    exact absurd hp (h p0)

end Inox.Joined
