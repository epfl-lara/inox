/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Lowered.TypedForall
import all Inox.Semantics

@[expose] public section


/-!
# Typing symbols in the intended model

The typing clauses of Inox, `((as typing!k T) mode x)`, are read today as `true` (`typingsTrue`),
which makes the quantifiers that they guard range over every value of the lowered sort, and is why
the proofs show the bodies of such quantifiers per shape of type. This module gives these clauses
their meaning instead: a symbol of the query that stands for the typing of `T` at the kind `k`,
interpreted in the intended model by the typing of the lowered values (`typingG`): at a lowered
value `v'`, it is `true` exactly where `v'` is the lowering of a value of the type `T`
(`TypingOf`). A graph that interprets the typing symbols so is `TypingGraph`.

- A call of a typing symbol that is `true` gives a value of the input that its argument is the
  lowering of (`typing_call_true`), which `forall_typed` takes: a quantifier guarded by typing
  symbols ranges over lowerings of typed values only.
- Where the lowering is a congruence for typing at the kind (`TypingCongr`), the call is the
  typing of any value that its argument is the lowering of (`typing_call_exact`), which is how a
  typing clause of a source expression of the input is lowered.

The facts that the clauses of Inox state of typings, their one-step unfoldings, hold of these
symbols by `typed_unfold`.
-/

namespace Inox.Lowered

open Inox.Semantics

variable {G : Graph} {O : Oracle} {Ps P : Program} {C : Codes}

open Classical in
/-- The interpretation of the typing symbol of the type `T` at the kind `k` in `env`, in the
intended model: `true` at the lowerings of values of `T`. -/
noncomputable def typingG (O : Oracle) (Ps : Program) (K : CMap) (C : Codes)
    (env : Env) (k : LK) (T : Ty) : List Value → Result Value
  | [v'] => .Ok (.BoolV (decide (TypingOf O Ps K C env k T v')))
  | _ => .Stuck

end Inox.Lowered
