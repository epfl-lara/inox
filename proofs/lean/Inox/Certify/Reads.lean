/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.ReadOnce
public import Inox.Certify.Rules
public import Inox.Rules.Arrange
public import Inox.Joined.NamedLams
public import Inox.Joined.PerLinkCheck

@[expose] public section

/-!
# The checks of the link, reading the certificate once

The functions that the verdict (`Inox/Certify/Check.lean`) runs on each reading of the script read
the datatypes, the signatures and the variables of the certificate once (`Inox/ReadOnce.lean`).
-/

namespace Inox.Certify

open Inox.Bridge Inox.Joined

set_option Elab.async false in
read_once Link.sig Link.ctxTab

/-- The signature of the names that a link matches, and the kinds of the variables of the input, each where it
is first needed. They are computed of what `linkReadsOf` has. -/
structure SigReads where
  sig : Thunk Inox.Lowered.LSig
  ctx : Thunk (List (Inox.Semantics.Id × Option (Inox.Semantics.Expr × Inox.Lowered.LK)))

/-- The signature and the kinds of the variables of `L` with the input `R`. -/
def sigReadsOf (L : Link) (R : InputRead) : SigReads :=
  { sig := Thunk.mk fun _ => L.sig R
    ctx := Thunk.mk fun _ => L.ctxTab R }

/-- `Link.sig`, of what is read once. -/
def linkSigR (L : Link) (R : InputRead) : Inox.Lowered.LSig := (sigReadsOf L R).sig.get
/-- `Link.ctxTab`, of what is read once. -/
def linkCtxR (L : Link) (R : InputRead) : List (Inox.Semantics.Id × Option (Inox.Semantics.Expr × Inox.Lowered.LK)) := (sigReadsOf L R).ctx.get

theorem linkSig_eq_R : @Link.sig = @linkSigR := rfl

theorem linkCtx_eq_R : @Link.ctxTab = @linkCtxR := rfl

set_option Elab.async false in
read_once freeBodies linkQuants sourceCheck predsCheck Link.choose chooseParts witDiffs linkCheck typedCheck
  fnTCheck chooseNamed cxsOk okSkolems rulesCheck Link.guardSyms safeFree Inox.Rules.strictInsts Inox.Rules.arranged
  Link.totalDisp

end Inox.Certify
