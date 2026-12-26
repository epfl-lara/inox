/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Lowered.Kinds
import all Inox.Semantics

@[expose] public section


/-! The structural equality of types and expressions (`tyBeq`, `exprBeq`) holds of a type and
itself: its fuel, the depth of the first argument, is enough. -/

namespace Inox

open Inox.Semantics

theorem tysBeq_refl : ∀ Ts : List Ty, tysBeq Ts Ts = true
  | [] => rfl
  | T :: Ts => by simp only [tysBeq, tyBeq_refl T, tysBeq_refl Ts, Bool.and_self]

theorem Lowered.tysEqB_refl (Ts : List Ty) : Lowered.tysEqB Ts Ts = true := tysBeq_refl Ts

theorem Lowered.tyEq_refl (n : Nat) (T : Ty) : Lowered.tyEq n T T = true := tyBeq_refl T

end Inox
