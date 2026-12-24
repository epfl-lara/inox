/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Encoded
public import Inox.Simplified
import all Inox.Semantics

@[expose] public section

/-!
# The encodings of the bags of a solution

The encoding of a canonical bag (`encodeBag`) is of the encoder's datatype also as `OfTy` types
values, so that a solution of an input with bags gives values of the variables of its encoding.
-/

namespace Inox.Bags

open Inox.Semantics

section Typed
variable {N : Names} {inv bi eq : Id} {K : Value → Prop} {E : Value → Value → Bool} {T0 : Ty}

/-- The encodings are of the encoder's datatype as `OfTy` types values. -/
theorem ofTy_entries {fns : List FunDef} {cs : List Constructor} {ss : List ADTSort}
    {is : List Interpretation} {eqm : FunctionEquality} {ft : FunctionTypes}
    (hP : HasBags N (.Program fns cs ss is eqm ft)) (hS : HasSort N inv bi (.Program fns cs ss is eqm ft))
    (hE0 : erase_all [T0] = [T0]) (hK : ∀ v, K v → Inox.Simplified.OfTy cs ss T0 v) :
    ∀ {xs : List BagEntry}, Canon E K xs →
      Inox.Simplified.OfTy cs ss (.ADTType N.bag [T0]) (encodeEntries N T0 xs)
  | [], _ => by
    obtain ⟨-, hsort, hleaf⟩ := hS
    exact .adt hleaf hsort rfl (by simp [Inox.Simplified.substParams]; exact .nil) hE0
  | .BagEntry x n :: rest, ⟨hx, _, _, hrest⟩ => by
    have hr := ofTy_entries hP hS hE0 hK hrest
    obtain ⟨-, hnode, helem⟩ := hP
    obtain ⟨-, hsort, -⟩ := hS
    refine .adt hnode hsort rfl ?_ hE0
    simp only [Inox.Simplified.substParams, Inox.Simplified.substTy, Inox.Simplified.substTys,
      List.zip, List.zipWith, List.lookup, beq_self_eq_true, Option.getD_some]
    refine .cons (.int 0) (.cons ?_ (.cons hr .nil))
    refine .adt helem hsort rfl ?_ hE0
    simp only [Inox.Simplified.substParams, Inox.Simplified.substTy, List.zip, List.zipWith,
      List.lookup, beq_self_eq_true, Option.getD_some]
    exact .cons (hK x hx) (.cons (.int n) .nil)

/-- The encodings of the bags are of the encoder's bags as `OfTy` types values. -/
theorem ofTy_bag {fns : List FunDef} {cs : List Constructor} {ss : List ADTSort}
    {is : List Interpretation} {eqm : FunctionEquality} {ft : FunctionTypes}
    (hP : HasBags N (.Program fns cs ss is eqm ft)) (hS : HasSort N inv bi (.Program fns cs ss is eqm ft))
    (hW : HasWrap N eq (.Program fns cs ss is eqm ft))
    (hE0 : erase_all [T0] = [T0]) (hK : ∀ v, K v → Inox.Simplified.OfTy cs ss T0 v)
    {xs : List BagEntry} (hxs : Canon E K xs) :
    Inox.Simplified.OfTy cs ss (.ADTType N.wbag [T0]) (encodeBag N T0 xs) := by
  have ht := ofTy_entries hP hS hE0 hK hxs
  obtain ⟨hwrap, hwbag⟩ := hW
  refine .adt hwrap hwbag rfl ?_ hE0
  simp only [Inox.Simplified.substParams, Inox.Simplified.substTy, Inox.Simplified.substTys,
    List.zip, List.zipWith, List.lookup, beq_self_eq_true, Option.getD_some]
  exact .cons ht .nil

end Typed

end Inox.Bags
