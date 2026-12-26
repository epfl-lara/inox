/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.Foralls
public import Inox.Lowered.AcceptsProps
import all Inox.Semantics

@[expose] public section

/-!
# The lowering is total on the quantifiers

The quantifiers of the input whose parameters the link gives sorts of the query (`guardedParams`) are
lowered, whatever their types, where their bodies are well typed (`lowerForallG_accepts`): the
counterpart of `Lowered/Accepts.lean` for what `lowerForallG` lowers.
-/

namespace Inox.Joined

open Inox.Semantics Inox.Lowered

/-- **The lowering accepts every quantifier over parameters that the link gives sorts of the query**, of
any types, whose body is a well-typed Boolean, where the query's names of the parameters are new. -/
theorem lowerForallG_accepts {S : LSig} {lc : List Param → Expr → Option Id}
    {M : List (Id × List Ty × Id)} {tys : List (Id × LK × Ty)} {ge fe : Ty → Option (Ty × LK)}
    {γ : List (Id × Id)} {ps ps' : List Param} {b : Expr} {xs : List Id} {ks : List LK}
    {gs : List (Option Id)} {Δ : Id → Option Ty}
    (ht : S.baseTy = true) (hSL : S.loose = false) (hqt : S.quants = true)
    (sig : guardedParams S M tys ge fe γ ps xs = some (ps', ks, gs))
    (hn : (param_ids ps').Nodup) (hl : (param_ids ps').length = ps.length)
    (sigK : ParamKinds S ps ks) (hb : WT S lc (bindPs Δ ps) b .BooleanType) :
    ∃ N, ∀ Γ, CtxAt S Δ Γ → FreshIn Γ (param_ids ps') → ∀ n, N ≤ n → ∀ bs, ∃ e',
      lowerForallG S lc M tys ge fe γ bs n Γ ps b xs = some e' := by
  obtain ⟨N, h⟩ := (lower_accepts (L := lower S lc) hb _ rfl).1
  refine ⟨N, fun Γ hΓ hf n hN bs => ?_⟩
  obtain ⟨b', h⟩ := h _ (ctxAt_foralls hΓ hl hn hf sigK).1 n hN
  have : ∃ b'', lowerBody S lc n (forallsCtx Γ (param_ids ps) (param_ids ps') ks)
      (bodiesOf bs (param_ids ps')) b = some b'' := by
    unfold lowerBody
    cases (bodiesOf bs (param_ids ps')).find? _ with
    | some c => exact ⟨c, rfl⟩
    | none => exact ⟨b', by simp [h, atK, Inox.Lowered.Sub]⟩
  obtain ⟨b'', h⟩ := this
  simp [lowerForallG, ht, hSL, hqt, sig, hn, h]

end Inox.Joined
