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
read_once freeBodies linkQuants sourceCheck predsCheck Link.choose chooseParts witDiffs linkCheck typedCheck
  fnTCheck chooseNamed cxsOk rulesCheck Link.guardSyms safeFree Inox.Rules.strictInsts Inox.Rules.arranged

end Inox.Certify
