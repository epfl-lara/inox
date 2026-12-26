/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Certify.DefClauses
import all Cpc.Logos
import all Cpc.LogosTerm
import all Cpc.Parser
import all Cpc.SmtEval
import all Cpc.SmtModelDefs
import all Cpc.SmtValueOrder
import all Logos.Parser.Core
import all Logos.Parser.Datatypes
import all Logos.Sexp
import all Inox.Semantics

@[expose] public section
/-!
# Guards that hold

A call of a recursive function has a value where its guard holds: that the evaluation of its body ends, after
at most some calls. Where the arguments are constructions that the steps write out, the tests of the guard
are of these, and the guard is a formula that `truthOf` decides. `closeGuards` drops the guards that hold.
-/

namespace Inox.Certify

open Eo SmtEval Smtm Inox.Fresh Inox.Extend Inox.Model Inox.Semantics Inox.Bridge

/-- The truth of a formula over tests of constructions and equalities of a term with itself, where these
decide it. -/
def truthOf : SmtTerm → Option Bool
  | .Boolean b => some b
  | .not a => (truthOf a).map (!·)
  | .and a b => match truthOf a, truthOf b with
    | some x, some y => some (x && y)
    | some false, none => if __smtx_typeof b = .Bool then some false else none
    | none, some false => if __smtx_typeof a = .Bool then some false else none
    | _, _ => none
  | .or a b => match truthOf a, truthOf b with
    | some x, some y => some (x || y)
    | some true, none => if __smtx_typeof b = .Bool then some true else none
    | none, some true => if __smtx_typeof a = .Bool then some true else none
    | _, _ => none
  | .eq a b => if selIn a = selIn b then some true else none
  | .Apply (.DtTester s d i) x => match testerR s d i (selIn x) with
    | .Boolean b => some b
    | _ => none
  | _ => none

/-- The calls of `J`, without their guards where these hold by the definitions that `norm` reads. -/
def closeGuards (norm : SmtTerm → SmtTerm) (J : List (SmtTerm × SmtTerm)) : List (SmtTerm × SmtTerm) :=
  J.map fun q => if truthOf (norm q.1) = some true then (.Boolean true, q.2) else q

theorem truthOf_sound (hty : LogosTyping) {M : SmtModel} (hw : model_wf M) : ∀ {t : SmtTerm} {b : Bool},
    truthOf t = some b → __smtx_model_eval M t = .Boolean b := by
  intro t
  fun_induction truthOf t with
  | case1 b => intro _ h; cases h; rfl
  | case2 a ih =>
    intro b h
    obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp h
    show __smtx_model_eval_not _ = _
    rw [ih hx]; rfl
  | case3 a b x y hy hx iha ihb =>
    intro _ h; cases h
    show __smtx_model_eval_and _ _ = _
    rw [iha hx, ihb hy]
    rfl
  | case4 a b hy hx ht iha ihb =>
    intro _ h; cases h
    obtain ⟨y, hy⟩ := eval_bool hty hw ht
    show __smtx_model_eval_and _ _ = _
    rw [iha hx, hy]
    rfl
  | case6 a b hy hx ht iha ihb =>
    intro _ h; cases h
    obtain ⟨y, hy⟩ := eval_bool hty hw ht
    show __smtx_model_eval_and _ _ = _
    rw [ihb ‹_›, hy]
    cases y <;> rfl
  | case9 a b x y hy hx iha ihb =>
    intro _ h; cases h
    show __smtx_model_eval_or _ _ = _
    rw [iha hx, ihb hy]
    rfl
  | case10 a b hy hx ht iha ihb =>
    intro _ h; cases h
    obtain ⟨y, hy⟩ := eval_bool hty hw ht
    show __smtx_model_eval_or _ _ = _
    rw [iha ‹_›, hy]
    rfl
  | case12 a b hy hx ht iha ihb =>
    intro _ h; cases h
    obtain ⟨y, hy⟩ := eval_bool hty hw ht
    show __smtx_model_eval_or _ _ = _
    rw [ihb ‹_›, hy]
    cases y <;> rfl
  | case15 a b he =>
    intro _ h; cases h
    show __smtx_model_eval_eq _ _ = _
    rw [← eval_selIn hty hw a, ← eval_selIn hty hw b, he]
    exact Inox.Fresh.eval_eq_self _
  | case17 s d i x b hb =>
    intro _ h; cases h
    have h := eval_testerR hty hw s d i (selIn x)
    rw [hb] at h
    simp only [__smtx_model_eval, eval_selIn hty hw x] at h ⊢
    exact h.symm
  | _ => intro _ h; cases h

/-- The calls of `closeGuards` have values where their guards hold, where those of `J` do. -/
theorem inv_closeGuards [FunTyping] [FunCodes] {G : Graph} {O : Oracle} {P : Program} {D : List Data}
    {S : List Sig} (hty : LogosTyping) {M : SmtModel} (hw : model_wf M) {norm : SmtTerm → SmtTerm}
    (hn : ∀ t, __smtx_model_eval M (norm t) = __smtx_model_eval M t) {J : List (SmtTerm × SmtTerm)}
    (hJ : Inv G O P D S M J) : Inv G O P D S M (closeGuards norm J) := by
  intro q hq hg
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
  by_cases h : truthOf (norm p.1) = some true
  · simp only [h, ite_true]
    exact hJ p hp ((hn _).symm.trans (truthOf_sound hty hw h))
  · simp only [h, ite_false] at hg ⊢
    exact hJ p hp hg

end Inox.Certify
