/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.HasTypeTcv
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
# Values that any answers give a type are values of type-checked closures

`tcv_of_has_type` says it of the oracle's answers. Congruence and the typings of function values ask
it of any answers that agree with determination: of those that say `true` wherever determination
doesn't say `false` (`openAns`). It holds at the same types, sets, bags and maps included
(`open_hasTy`).
-/

namespace Inox.Joined

open Inox.Semantics

/-- The values that any answers that agree with determination give a type of `HasTyOk`, in an
environment of such types, are values of type-checked closures of it. -/
theorem open_hasTy {O : Oracle} (hO : O.Sound) {fs : List FunDef} {cs : List Constructor}
    {ss : List ADTSort} {is : List Interpretation} {eqs : FunctionEquality} {ft : FunctionTypes}
    [hC : AdmitsCaptured (.admitted O (.Program fs cs ss is eqs ft)) O (.Program fs cs ss is eqs ft)]
    (hTW : O.Answered) (hF : HasTyFields (.Program fs cs ss is eqs ft)) (v : Value)
    (tenv : List TypeBinding) (T : Ty) (vars : List Binding) (hE : HasTyEnv ss tenv)
    (hT : HasTyOk ss T = true)
    (hQ : EqCov (.Program fs cs ss is eqs ft) (erase (Intended.resolveT tenv T)))
    (h : O.rhsWith (openAns O) (.has_type (.Program fs cs ss is eqs ft) (.Env tenv vars) v T) = true) :
    TCV O (.Program fs cs ss is eqs ft) (erase (Intended.resolveT tenv T)) v :=
  tcv_of_parts hO hTW (hasTy_parts hF) v tenv T vars
    ⟨by simpa only [hasTyOk_erase, pSs] using hasTy_resolve hE hT, hQ⟩ h

end Inox.Joined
