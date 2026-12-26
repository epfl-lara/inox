/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Alpha
public import Inox.Joined.ClosedEnv
public import Inox.Joined.TypingGraphTy
public import Inox.Lowered.Lower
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
# Types that are the same up to the names of the variables they bind

Typings at two types that mention no variables and differ only in the names of the variables of
their refinements and of their parameters are equivalent questions (`sq_has_type_alpha`), which
oracles answer alike (`tyAlpha_has_type`). A certificate names one typing symbol for all of these
types, whose interpretation is the same (`typingGB_alpha`).
-/

namespace Inox.Joined

open Inox.Semantics Inox.Lowered

/-- The types are the same, or mention no variables and are the same up to the names of the
variables that they bind. -/
def tyAlpha (T U : Ty) : Bool :=
  tyEq 100 T U || tyEq 100 (erase T) (erase U) && (match Inox.Alpha.pairT 100 [] T U with
    | some [] => true
    | _ => false)

/-- Typings at types that are the same up to the names of their bound variables, and have no free
variables, are equivalent questions, whatever the environments. -/
theorem sq_has_type_alpha {P : Program} {tys : List TypeBinding} {v1 v2 : List Binding}
    {v : Value} {T' T : Ty} (h : pair_type tys tys [] T' T = some []) :
    QEquiv.SQ (.has_type P (.Env tys v1) v T') (.has_type P (.Env tys v2) v T) :=
  .inr (.step (.has_type (Equivalent.eqv_refl v) ⟨tys, tys, v1, v2, [], rfl, rfl, [], h,
    fun x y qs hq hm => by
      simp only [pair_var, Option.some.injEq] at hq
      subst hq
      exact absurd (hm _ List.mem_cons_self) (by simp)⟩))

/-- A value is of two types that are the same up to the names of the variables they bind alike. -/
theorem tyAlpha_has_type {O : Oracle} {P' : Program} (hT : O.TypingWF P') {P : Program}
    {T U : Ty} (h : tyAlpha T U = true) (E : List Binding) (v : Value) :
    O.has_type P (.Env [] E) v T = O.has_type P (.Env [] E) v U := by
  simp only [tyAlpha, Bool.or_eq_true, Bool.and_eq_true] at h
  rcases h with h | ⟨-, h⟩
  · rw [tyEq_eq _ _ _ h]
  · split at h
    · next hp => exact hT.respecting _ _ (sq_has_type_alpha ((Inox.Alpha.pair_ok 100).2 _ _ _ _ hp))
    · cases h

theorem tyAlpha_erase {T U : Ty} (h : tyAlpha T U = true) : erase T = erase U := by
  simp only [tyAlpha, Bool.or_eq_true, Bool.and_eq_true] at h
  rcases h with h | h
  · rw [tyEq_eq _ _ _ h]
  · exact tyEq_eq _ _ _ h.1

set_option linter.concreteInstances false in
/-- Two types that are the same up to the names of the variables they bind are of the same function
values that no answer rules out. -/
theorem openFn_alpha [Inox.Bridge.FunTyping] [Inox.Bridge.FunCodes] {O : Oracle} {P' : Program} (hT : O.TypingWF P') {P : Program} {E : List Binding}
    {T U : Ty} (h : tyAlpha T U = true) (v : Value) :
    OpenFn O P (.Env [] E) T v ↔ OpenFn O P (.Env [] E) U v := by
  have he := tyAlpha_erase h
  have hF : isFnTy T = isFnTy U := by rw [← isFnTy_erase_eq, he, isFnTy_erase_eq]
  have hd : O.DetC QEquiv.SQ (.has_type P (.Env [] E) v T) false ↔
      O.DetC QEquiv.SQ (.has_type P (.Env [] E) v U) false := by
    simp only [tyAlpha, Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with h | ⟨-, h⟩
    · rw [tyEq_eq _ _ _ h]
    · split at h
      · next hp =>
        have hq := sq_has_type_alpha (P := P) (tys := []) (v1 := E) (v2 := E) (v := v)
          ((Inox.Alpha.pair_ok 100).2 _ _ _ _ hp)
        exact ⟨fun h => h.inv hT.rhs_sq hq,
          fun h => h.inv hT.rhs_sq (Inox.QEquiv.sq_equivalence.symm hq)⟩
      · cases h
  simp only [OpenFn, he, hF, hd]

set_option linter.concreteInstances false in
/-- The typing symbols of two types that are the same up to the names of the variables they bind
have one interpretation. -/
theorem typingGB_alpha [Inox.Bridge.FunTyping] [Inox.Bridge.FunCodes] {O : Oracle} {P' : Program}
    (hT : O.TypingWF P') {s : Mng} {D : List Inox.Bridge.Data} {P : Program} {K : CMap} {C : Codes}
    {E : List Binding} {k : LK} {T U : Ty} (h : tyAlpha T U = true) :
    typingGB s D O P K C (.Env [] E) k T = typingGB s D O P K C (.Env [] E) k U := by
  have e : s.Holds O P K C (.Env [] E) k T = s.Holds O P K C (.Env [] E) k U := funext fun w' =>
    propext (by simp only [Mng.Holds, TypingAt, TypingOf, LTyped, OpenAt, tyAlpha_has_type hT h,
      openFn_alpha hT h])
  have eC : s.HoldsC O P K C (.Env [] E) k T = s.HoldsC O P K C (.Env [] E) k U :=
    funext fun w' => by
      have hF : isFnTy T = isFnTy U := by
        rw [← isFnTy_erase_eq, tyAlpha_erase h, isFnTy_erase_eq]
      show (s.Holds O P K C (.Env [] E) k T w' ∧ _) = (_ ∧ _)
      rw [e, hF]
      simp only [TypingAtC, tyAlpha_has_type hT h]
  funext ws
  rcases ws with _ | ⟨w, _ | ⟨_, _⟩⟩
  · rfl
  · simp only [typingGB]
    exact congrArg (fun b => Result.Ok (Value.BoolV b)) (decide_eq_decide.mpr (by rw [e, eC]))
  · rfl

end Inox.Joined
