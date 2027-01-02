/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.BagInput.QuantPremises
public import Inox.BagInput.GuardedProgram
public import Inox.BagInput.GuardedSteps
public import Inox.BagInput.GenericCopies
public import Inox.BagInput.CheckInput
public import Inox.Intended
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
# The guarded interpretations keep what the arms of inputs with bags ask of the interpretations

`QuantInterpsOk` of the interpretations `is` gives it of their guarded versions (`QuantInterpsOk.guardInterps`),
where the interpretations of the guarded functions are pure (`GuardedInterpsOk`). The guarded bodies are pure, so
the bodies that aren't pure are those of `is`, unchanged, and the input looks them up alike
(`lookup_guardInterps_impure`). Only two parts read the program: the types of the lambdas of the
interpretations, which the guarded program lists as the program does (`guardedOk_guarded`), and the check of the
bags of the bodies at the instances that the program accepts, which reads only the types of the program
(`bagsOk_interps`), whose instances the program accepts where the guarded one does (`instances_ok_of_guarded`).
-/

namespace Inox.BagInput

open Inox.Semantics Inox.Bags Inox.Encoded Inox.Input Inox.Joined

/-! ## The check of the bags doesn't read the interpretations -/

section
variable {K : EncCfg} {fs : List FunDef} {cs : List Constructor} {ss : List ADTSort} {is js : List Interpretation}
  {eqv : FunctionEquality} {ft : FunctionTypes} {gt : List Inst} {sub : List Param}

theorem truthOk_interps (ctx : List Param) (a : Expr) :
    Encoded.truthOk (.Program fs cs ss is eqv ft) gt sub ctx a = Encoded.truthOk (.Program fs cs ss js eqv ft) gt sub ctx a := by
  unfold Encoded.truthOk; rw [type_of_interps (js := js)]

theorem truthsOk_interps (ctx : List Param) :
    ∀ es : List Expr, Encoded.truthsOk (.Program fs cs ss is eqv ft) gt sub ctx es =
      Encoded.truthsOk (.Program fs cs ss js eqv ft) gt sub ctx es
  | [] => rfl
  | a :: es => by simp only [Encoded.truthsOk, truthOk_interps (js := js), truthsOk_interps ctx es]

theorem bagOkAt_interps (ctx : List Param) (a : Expr) :
    bagOkAt K (.Program fs cs ss is eqv ft) gt sub ctx a = bagOkAt K (.Program fs cs ss js eqv ft) gt sub ctx a := by
  unfold bagOkAt; rw [type_of_interps (js := js)]

theorem bagsOk_interps_lt : ∀ n : Nat,
    (∀ e ctx, sizeOf e < n → bagsOk K (.Program fs cs ss is eqv ft) gt sub ctx e =
      bagsOk K (.Program fs cs ss js eqv ft) gt sub ctx e) ∧
    (∀ es ctx, sizeOf es < n → bagsOkL K (.Program fs cs ss is eqv ft) gt sub ctx es =
      bagsOkL K (.Program fs cs ss js eqv ft) gt sub ctx es) ∧
    ∀ es ctx, sizeOf es < n → bagsOkP K (.Program fs cs ss is eqv ft) gt sub ctx es =
      bagsOkP K (.Program fs cs ss js eqv ft) gt sub ctx es
  | 0 => ⟨fun _ _ h => absurd h (Nat.not_lt_zero _), fun _ _ h => absurd h (Nat.not_lt_zero _),
      fun _ _ h => absurd h (Nat.not_lt_zero _)⟩
  | n + 1 => by
    obtain ⟨he, hl, hp⟩ := bagsOk_interps_lt n
    refine ⟨fun e ctx h => ?_, fun es ctx h => ?_, fun es ctx h => ?_⟩
    · cases e <;> simp at h <;>
        simp (disch := omega) only [bagsOk, he, hl, hp, truthOk_interps (js := js), truthsOk_interps (js := js),
          bagOkAt_interps (js := js), type_of_interps (js := js)]
    · cases es <;> simp at h <;> simp (disch := omega) only [bagsOkL, he, hl]
    · cases es with
      | nil => simp only [bagsOkP]
      | cons p es =>
        obtain ⟨a, b⟩ := p
        simp at h
        simp (disch := omega) only [bagsOkP, he, hp]

/-- The check of the bags of an expression doesn't read the interpretations of the program. -/
theorem bagsOk_interps (ctx : List Param) (e : Expr) :
    bagsOk K (.Program fs cs ss is eqv ft) gt sub ctx e = bagsOk K (.Program fs cs ss js eqv ft) gt sub ctx e :=
  (bagsOk_interps_lt (sizeOf e + 1)).1 e ctx (Nat.lt_succ_self _)

end

/-! ## The guarded interpretations whose bodies aren't pure -/

section
variable {C : Coverage} {R0 Re : InputRead}

/-- An interpretation whose body isn't pure is its own guarded version: the guarded bodies are of pure ones. -/
theorem guardInterp_impure {is : List Interpretation} (hok : GuardedInterpsOk C R0 Re is) {f : Id} {us : List Ty}
    {qs : List Id} {pts : List Ty} {r : Ty} {b : Expr} (hm : Interpretation.Interpretation f us qs pts r b ∈ is)
    (hb : pure_expr R0.sorts b = false) :
    guardInterp C R0 Re (.Interpretation f us qs pts r b) = .Interpretation f us qs pts r b := by
  rcases guardInterp_cases (C := C) (R0 := R0) (Re := Re) f us qs pts r b with hg | ⟨-, -, -, -, -, -, -, hk, -, -⟩
  · exact hg
  · rw [hok.guardedPure _ _ _ _ _ _ hm hk] at hb; cases hb

/-- A member of the guarded interpretations whose body isn't pure is a member of the interpretations. -/
theorem mem_guardInterps_impure {is : List Interpretation} (hok : GuardedInterpsOk C R0 Re is) {f : Id}
    {us : List Ty} {qs : List Id} {pts : List Ty} {r : Ty} {b : Expr}
    (hm : Interpretation.Interpretation f us qs pts r b ∈ guardInterps C R0 Re is)
    (hb : pure_expr R0.sorts b = false) : Interpretation.Interpretation f us qs pts r b ∈ is := by
  rcases mem_guardInterps_ok hok hm with hi | ⟨hp, -⟩
  · exact hi
  · rw [hp] at hb; cases hb

/-- The guarded interpretations look up an interpretation whose body isn't pure as the interpretations do. -/
theorem lookup_guardInterps_impure {is : List Interpretation} (hok : GuardedInterpsOk C R0 Re is) {f : Id}
    {tps us : List Ty} {qs : List Id} {pts : List Ty} {r : Ty} {b : Expr}
    (hl : lookup_interpretation is f tps = .Ok (.Interpretation f us qs pts r b))
    (hb : pure_expr R0.sorts b = false) :
    lookup_interpretation (guardInterps C R0 Re is) f tps = .Ok (.Interpretation f us qs pts r b) := by
  have hm := (lookup_interpretation_spec hl).2.2
  rw [guardInterps, lookup_interpretation_map_of (interpKey_guardInterp C R0 Re) hl, guardInterp_impure hok hm hb]

/-- The body that the guarded interpretations look up for a function that `guardCheck` accepts is pure where the one
that the interpretations look up is. -/
theorem inBody_guardInterps_pure {is : List Interpretation} {f : Id}
    (hk : guardCheck C R0 Re f = true) (h : pure_expr R0.sorts (inBody { R0 with interps := is } f) = true) :
    pure_expr R0.sorts (inBody { R0 with interps := guardInterps C R0 Re is } f) = true := by
  unfold inBody at h ⊢
  dsimp only at h ⊢
  cases hl : lookup_interpretation is f [] with
  | Ok i =>
    rw [hl] at h
    obtain ⟨g, us, qs, pts, r, c⟩ := i
    dsimp only at h
    rw [guardInterps, lookup_interpretation_map_of (interpKey_guardInterp C R0 Re) hl]
    rcases guardInterp_cases (C := C) (R0 := R0) (Re := Re) g us qs pts r c with hg | ⟨T', y, -, -, -, -, -, -, -, hg⟩
    · rw [hg]; exact h
    · rw [hg]
      obtain ⟨rfl, -, -⟩ := lookup_interpretation_spec hl
      exact pure_guarded (T' := T') (y := y) hk h
  | Stuck =>
    rw [hl] at h
    rw [guardInterps, lookup_interpretation_map_stuck (interpKey_guardInterp C R0 Re) hl]
    exact h
  | OutOfFuel => exact absurd hl lookup_interpretation_ne_oof

/-- **The guarded interpretations keep what the arms of inputs with bags ask of the interpretations**, where the
interpretations of the guarded functions are pure. -/
theorem QuantInterpsOk.guardInterps {is : List Interpretation}
    (hq : QuantInterpsOk C R0 Re is) (hok : GuardedInterpsOk C R0 Re is) :
    QuantInterpsOk C R0 Re (guardInterps C R0 Re is) where
  wf := (guardedOk_guarded hok).wf
  quant f us ps pts r b hm hb := by
    have hi := mem_guardInterps_impure hok hm hb
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hq.quant f us ps pts r b hi hb
    refine ⟨h1, h2, fun gt T hgt hty => ?_, h4, h5, h6⟩
    have hgt' := instances_ok_of_guarded Oracle.base_soundRest hok gt hgt
    unfold InputRead.program at hty hgt' ⊢
    rw [type_of_interps (js := is)] at hty
    rw [bagsOk_interps (js := is)]
    exact h3 gt T hgt' hty
  qskel f us ps pts r b hm hb := hq.qskel f us ps pts r b (mem_guardInterps_impure hok hm hb) hb
  closedQ f us qs pts r b hm hb := hq.closedQ f us qs pts r b (mem_guardInterps_impure hok hm hb) hb
  covered f us qs pts r b hm hb := by
    obtain ⟨hl, hT, hc⟩ := hq.covered f us qs pts r b (mem_guardInterps_impure hok hm hb) hb
    exact ⟨lookup_guardInterps_impure hok hl hb, hT, hc⟩
  ground f us qs pts r b hm := by
    obtain ⟨qs0, c, hi, hg, -⟩ := mem_guardInterps (C := C) (R0 := R0) (Re := Re) hm
    exact hq.ground f us qs0 pts r c hi
  closed := hq.closed
  guarded f hk := by
    rw [withInterps, guardCheck_interps_r, guardCheck_interps_l] at hk
    have h := hq.guarded f (by rw [withInterps, guardCheck_interps_r, guardCheck_interps_l]; exact hk)
    exact inBody_guardInterps_pure hk h

end

end Inox.BagInput
