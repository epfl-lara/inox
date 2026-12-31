/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.BagInput.EncodedAdmits
public import Inox.BagInput.FnsForward
public import Inox.LamCheck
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
# The encodings of the lambdas of the input for a coverage

`lamEnc_of`: where the checks hold, the closures of the lambdas `L` of the input whose type
bindings make an instantiation that the certificate lists have the encodings that `LamEnc` asks, at
the types of elements `elemsAt C` and the configuration `K_of C`. The types of the elements of the
coverage have no type parameters (`elemsClosedCheck`), so that the type bindings don't change them.
-/

namespace Inox.BagInput

open Inox.Semantics Inox.Bags Inox.Typing Inox.Encoded Inox.Input Inox.Joined

/-- The types of the elements of the coverage have no type parameters. -/
def elemsClosedCheck (C : Coverage) : Bool := C.elems.all fun p => closedTy p.2

section
variable {O : Oracle} {L : BagLink} {C : Coverage} {R0 Re : InputRead}

theorem lamEnc_of (hO : O.Sound) (hTW : O.Answered) (hR : O.Respects) (hok : C.Ok) (h : coverCheck L C R0 Re = true)
    (hi : Interprets Re.interps (addedInterps C.names C.plain.sig Re)) (hc : sigOfCheck C = true)
    (hcl : elemsClosedCheck C = true)
    {g : List (Id × Kind) → Expr → Kind} {P : Program} {gt : List Inst}
    {Le Ls : List LambdaEntry} {Cc : List (LambdaEntry × LamCert)}
    (hlc : lamsCheck C.names C.sig C.elems g (K_of C) P gt Le Cc = true)
    {ps : List Param} {b : Expr} {tys : List TypeBinding} (hn : TysRel C.names tys (encTBs C.names tys))
    (hin : ∀ ctx, mem_lambda ps b ctx Ls = true →
      ∃ c, (LambdaEntry.LambdaEntry ps b ctx, c) ∈ Cc ∧ c.sub = env_subst O tys) :
    LamEnc O C.names (sigOf C) (elemsAt C) (K_of C) P gt Ls (QLe C.names Le) ps b tys := by
  have h0 := tysAt_cover hO hTW hok h hi hc (Q := (sigOf C).quant)
  have hT : TysAt O C.names (sigOf C).quant (TeOf C.elems) (elemsAt C) tys (encTBs C.names tys) :=
    TysAt.of_nil hO h0 (fun i T hm => by
      have := List.all_eq_true.1 hcl _ hm
      simpa using this) hn
  obtain ⟨-, -, hfa, -, -⟩ := sigOfCheck_sound hc
  exact lamsCheck_sound hO (L := Ls) (sigOf_grows hfa) (coverCheck_sigOf hO hTW hR hok h hi hc).2.erased hlc hT hin

end

end Inox.BagInput
