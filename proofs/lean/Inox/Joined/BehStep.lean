/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.BehFund
import all Inox.Semantics

@[expose] public section


/-!
# Evaluation keeps Howe's closure, at every fuel

The cases of `BehCases` and `BehManual`, put together by induction on the size of the expression
(`hv_step`), then on the fuel (`hv_eval`).
-/

namespace Inox.Joined
open Inox.Semantics

set_option hygiene false in
macro "hv_fill" : tactic => `(tactic| first
  | assumption
  | exact IH _ (by omega)
  | exact fun a ha => IH a (by have := List.sizeOf_lt_of_mem ha; omega)
  | exact fun k c hm => ⟨IH k (by have := Inox.Equivalent.pair_size_left hm; omega),
      IH c (by have := Inox.Equivalent.pair_size_left hm; omega)⟩
  | exact fun vs' ws' h => ih _ (by omega) tys vs' ws' h)

variable {O : Oracle} {P : Program}

/-- The oracle answers alike on related values at every fuel at which unguarded evaluation one step
lower keeps Howe's closure (custom equalities of sorts run unguarded). -/
def HResp (O : Oracle) (P : Program) : Prop :=
  ∀ n, (0 < n → HvEval O P false (n - 1)) → HRespN O P n

end Inox.Joined
