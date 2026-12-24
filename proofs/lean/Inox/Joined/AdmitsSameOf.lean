/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.LevelsSafe
public import Inox.Joined.NoAsmTyped
public import Inox.Joined.NoAsmEquiv
public import Inox.Joined.TrpNoAsm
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
# The oracles of the typings admit the lambdas of the levels

An oracle that admits exactly the closures that the typings need admits closures equivalent to
admitted ones, and the closures of the lambdas of the levels in environments of related values (`admitsSame_of_typingWF`).
-/

namespace Inox.Joined
open Inox.Semantics

variable {O : Oracle} {P : Program} {GT : List (Id × List Ty × List Ty × Ty)}

/-- A closure equivalent to one that the typings need is one that they need. -/
theorem admitNeed_ev {v w : Value} (h : Inox.Equivalent.EV v w) (hv : O.AdmitNeed P v) :
    O.AdmitNeed P w :=
  hv.imp_right fun h' => h'.imp_right fun h' => (Inox.NoAsmEquiv.noAsmV_ev h).symm.trans h'

/-- An oracle of the typings admits the closures of the levels' lambdas in environments of related
values, and closures equivalent to admitted ones. -/
theorem admitsSame_of_typingWF (hTW : O.TypingWF P) : AdmitsSame O P GT where
  lam k σ Γ ps b U hl _ tys vs vs' _ hE hB := by
    refine (hTW.admits_iff _ _).2 ?_
    by_cases hN : O.AdmitsAll P ∨ progPartial P = true
    · exact hN.elim .inl fun h => .inr (.inl h)
    refine .inr (.inr ?_)
    have hA : ∀ T ps b e, admitted O P T (.ClosureV ps b e) = true →
        noAsmV (safeAll P) (.ClosureV ps b e) = true := fun _ _ _ _ h =>
      admitNeed_or (admitNeed_of_admitted hTW h) hN
    simp only [noAsmV, Bool.or_eq_true, Bool.and_eq_true]
    exact .inr ⟨lam_noAsm hl, noAsmFree_of_tenvp hA hE hB⟩
  ev T a ps b E hev hb ha := by
    cases a with
    | ClosureV qs c F =>
      have hN := admitNeed_ev hev (admitNeed_of_admitted hTW ha)
      simp only [admitted, hb, Bool.true_and, Bool.or_eq_true]
      exact .inr ((hTW.admits_iff _ _).2 hN)
    | _ => simp [admitted] at ha

end Inox.Joined
