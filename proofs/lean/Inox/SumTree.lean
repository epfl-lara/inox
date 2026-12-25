/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Bags
import all Inox.Semantics
import all Inox.FEval

@[expose] public section

/-!
# The encoder's trees whose keys all have positive multiplicities
-/

namespace Inox.Encoded
open Inox.Semantics Inox.Bags

/-- The trees of the encoder that give each of their keys a positive multiplicity: sums of elements of positive
multiplicities. -/
inductive SumTree (N : Names) : Value → Prop
  | leaf (tps : List Ty) : SumTree N (.ADTV N.leaf tps [])
  | elem (tps : List Ty) (k : Value) (n : Int) (hn : 0 < n) : SumTree N (.ADTV N.elem tps [k, .IntV n])
  | node (tps : List Ty) {a b : Value} (ha : SumTree N a) (hb : SumTree N b) :
      SumTree N (.ADTV N.node tps [.IntV 0, a, b])

end Inox.Encoded
