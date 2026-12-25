/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.AlphaTypes
public import Inox.Joined.Names
public import Inox.Joined.Truth
public import Inox.Lowered.TypingOf
import all Inox.FEval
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
# Variables whose refinements are constraints

The input gives a variable of a refined type, such as one of function values that a predicate
accepts, the type without the refinement, and has the refinement as a constraint: of `x` of the type
`(! T :var y :restrict p)`, it has `(let ((y x)) p)`. `refinedTy` puts the refinements back that a
type asks for, and `refinedTy_has_type` says that the variable has a value of the refined type where
the constraints hold.
-/

namespace Inox.Joined

open Inox.Semantics Inox.Lowered Inox.Bridge

/-- The type `T'` up to the names of its variables, if it is the type `T` of the variable `x` with
refinements that are among the constraints `cs`. -/
def refinedTy (cs : List Expr) (x : Id) (T : Ty) (T' : Ty) : Option Ty :=
  if tyAlpha T' T then some T else match T' with
  | .RefinementType y B p => (refinedTy cs x T B).bind fun B' => cs.findSome? fun
      | .Let y' (.Variable x') p' =>
        if x' == x && tyAlpha (.RefinementType y B p) (.RefinementType y' B' p') then
          some (.RefinementType y' B' p') else none
      | _ => none
  | _ => none

theorem refinedTy_alpha {cs : List Expr} {x : Id} {T T' T1 : Ty} (h : refinedTy cs x T T' = some T1) :
    tyAlpha T' T1 = true := by
  unfold refinedTy at h
  split at h
  · next ha => cases h; exact ha
  split at h
  · obtain ⟨B', -, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨c, -, h⟩ := List.exists_of_findSome?_eq_some h
    split at h
    · split at h
      · next hc =>
        cases h
        simp only [Bool.and_eq_true] at hc
        exact hc.2
      · cases h
    · cases h
  · cases h

/-- **A variable has a value of its type with the refinements that the constraints state.** -/
theorem refinedTy_has_type {O : Oracle} (hO : O.Sound) {P PW : Program} (hTW : O.TypingWF PW)
    {bs : List Binding} {cs : List Expr}
    (hcs : ∀ c ∈ cs, ∃ m, ftruth noGraph O P m (.Env [] bs) c = .Ok true) {x : Id} {v : Value}
    (hv : lookup_var bs x = .Ok v) {T : Ty} (ht : O.has_type P (.Env [] bs) v T = true) :
    ∀ {T' T1 : Ty}, refinedTy cs x T T' = some T1 → O.has_type P (.Env [] bs) v T1 = true := by
  intro T'
  induction T' using refinedTy.induct (T := T) with
  | case1 T' ha =>
    intro T1 h
    unfold refinedTy at h
    rw [ite_eq_left ha] at h
    cases h
    exact ht
  | case2 y B p hn ih =>
    intro T1 h
    unfold refinedTy at h
    rw [ite_eq_right hn] at h
    obtain ⟨B', hB, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨c, hc, h⟩ := List.exists_of_findSome?_eq_some h
    split at h
    · next y' x' p' =>
      split at h
      · next hx =>
        cases h
        simp only [Bool.and_eq_true, beq_iff_eq] at hx
        obtain ⟨rfl, -⟩ := hx
        obtain ⟨m, hm⟩ := hcs _ hc
        obtain ⟨w, hw, hb⟩ := ftruth_let hO Inox.FLocal.asmC_local hm
        rw [fevalA] at hw
        rw [show w = v from Result.Ok.inj (hw.symm.trans hv)] at hb
        exact (has_type_ref hO hTW).mpr ⟨ih hB, (Inox.Truth.ftruth_holds hO hTW hb).2⟩
      · cases h
    · cases h
  | case3 T' hn hr =>
    intro T1 h
    unfold refinedTy at h
    rw [ite_eq_right hn] at h
    split at h
    · exact absurd rfl (hr _ _ _)
    · cases h

end Inox.Joined
