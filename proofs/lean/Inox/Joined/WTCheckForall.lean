/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.AcceptsForall
public import Inox.Lowered.WTCheck
import all Inox.Semantics

@[expose] public section

/-!
# A checker of what `lowerForallG_accepts` needs

`checkForallG` decides the premises of `lowerForallG_accepts` (`Joined/AcceptsForall.lean`) of a
quantifier over parameters of any types, and names the condition that fails. Where it succeeds, the
quantifier is lowered (`checkForallG_accepts`).
-/

namespace Inox.Joined

open Inox.Semantics Inox.Lowered

/-- Whether the quantifier over `ps` with the body `b` is lowered to one over the names `xs`: the
parameters, their kinds and their guards in the query. -/
def checkForallG (S : LSig) (lc : List Param → Expr → Option Id) (tys0 : List Ty)
    (invOk : Id → List LK → Bool) (M : List (Id × List Ty × Id)) (tys : List (Id × LK × Ty))
    (ge fe : Ty → Option (Ty × LK)) (γ : List (Id × Id)) (Δ : Id → Option Ty) (ps : List Param)
    (b : Expr) (xs : List Id) : WTM (List Param × List LK × List (Option Id)) := do
  let e := Expr.Forall ps b
  req S.baseTy .quantifier e
  req (!S.loose) .quantifier e
  req S.quants .quantifier e
  let (ps', ks, gs) ← orFail (guardedParams S M tys ge fe γ ps xs) .quantifier e
  req (decide (param_ids ps').Nodup) .quantifier e
  req (decide ((param_ids ps').length = ps.length)) .quantifier e
  req (paramKindsB S ps ks) .quantifier e
  checkWT S lc tys0 invOk (bindPs Δ ps) b .BooleanType
  pure (ps', ks, gs)

/-- **A quantifier that the checker accepts is lowered**, whatever the types of its parameters,
where the query's names of the parameters are new. -/
theorem checkForallG_accepts {S : LSig} {lc : List Param → Expr → Option Id} {tys0 : List Ty}
    {invOk : Id → List LK → Bool} {M : List (Id × List Ty × Id)} {tys : List (Id × LK × Ty)}
    {ge fe : Ty → Option (Ty × LK)} {γ : List (Id × Id)} {Δ : Id → Option Ty} {ps ps' : List Param}
    {b : Expr} {xs : List Id} {ks : List LK} {gs : List (Option Id)}
    (hInv : ∀ c ks, invOk c ks = true → InvLw S lc c ks)
    (h : checkForallG S lc tys0 invOk M tys ge fe γ Δ ps b xs = .ok (ps', ks, gs)) :
    ∃ N, ∀ Γ, CtxAt S Δ Γ → FreshIn Γ (param_ids ps') → ∀ n, N ≤ n → ∀ bs, ∃ e',
      lowerForallG S lc M tys ge fe γ bs n Γ ps b xs = some e' := by
  simp only [checkForallG, bind_ok, orFail_ok, pure, Except.pure, Except.ok.injEq] at h
  obtain ⟨_, h1, _, hl, _, hq, ⟨ps1, ks1, gs1⟩, h2, _, h3, _, h4, _, h5, _, h6, h7⟩ := h
  cases h7
  exact lowerForallG_accepts (req_ok.mp h1) (by simpa using req_ok.mp hl) (req_ok.mp hq) h2 (of_decide_eq_true (req_ok.mp h3))
    (of_decide_eq_true (req_ok.mp h4)) (paramKindsB_spec (req_ok.mp h5)) (checkWT_sound hInv h6)

end Inox.Joined
