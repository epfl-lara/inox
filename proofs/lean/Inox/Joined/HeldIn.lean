/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Semantics

@[expose] public section

/-!
# The parts of values

The parts of a value at any depth (`HeldIn`): elements, fields, entries, and the values of the free
variables of closures and propositions; and values whose closures at any depth are of lambdas of a
predicate (`DeepBy`).
-/

namespace Inox.Joined
open Inox.Semantics

/-- The value `u` is a part of `v`: an element, a field, an entry, a key, a default, or the value of a
free variable of a closure or a proposition, at any depth. -/
inductive HeldIn : Value → Value → Prop where
  | refl (v : Value) : HeldIn v v
  | tuple {xs : List Value} {x u : Value} : x ∈ xs → HeldIn x u → HeldIn (.TupleV xs) u
  | adt {c : Id} {tps : List Ty} {xs : List Value} {x u : Value} : x ∈ xs → HeldIn x u →
      HeldIn (.ADTV c tps xs) u
  | set {t : Ty} {xs : List Value} {x u : Value} : x ∈ xs → HeldIn x u → HeldIn (.SetV t xs) u
  | bag {t : Ty} {xs : List BagEntry} {x u : Value} {k : Int} : BagEntry.BagEntry x k ∈ xs →
      HeldIn x u → HeldIn (.BagV t xs) u
  | mapKey {k t : Ty} {xs : List MapEntry} {x w d u : Value} : MapEntry.MapEntry x w ∈ xs →
      HeldIn x u → HeldIn (.MapV k t xs d) u
  | mapValue {k t : Ty} {xs : List MapEntry} {x w d u : Value} : MapEntry.MapEntry x w ∈ xs →
      HeldIn w u → HeldIn (.MapV k t xs d) u
  | mapDefault {k t : Ty} {xs : List MapEntry} {d u : Value} : HeldIn d u → HeldIn (.MapV k t xs d) u
  | clo {ps : List Param} {b : Expr} {tys : List TypeBinding} {vs : List Binding} {y : Id} {x u : Value} :
      occurs_free y (.Lambda ps b) = true → lookup_var vs y = .Ok x → HeldIn x u →
        HeldIn (.ClosureV ps b (.Env tys vs)) u
  | prop {e : Expr} {tys : List TypeBinding} {vs : List Binding} {y : Id} {x u : Value} :
      occurs_free y e = true → lookup_var vs y = .Ok x → HeldIn x u → HeldIn (.PropV e (.Env tys vs)) u

/-- The closures that `v` holds, at any depth, are of lambdas of `C`. -/
def DeepBy (C : List Param → Expr → Prop) (v : Value) : Prop :=
  ∀ ps b e, HeldIn v (.ClosureV ps b e) → C ps b

theorem HeldIn.trans {v w u : Value} (h : HeldIn v w) (h' : HeldIn w u) : HeldIn v u := by
  induction h with
  | refl => exact h'
  | tuple hx _ ih => exact .tuple hx (ih h')
  | adt hx _ ih => exact .adt hx (ih h')
  | set hx _ ih => exact .set hx (ih h')
  | bag hx _ ih => exact .bag hx (ih h')
  | mapKey hx _ ih => exact .mapKey hx (ih h')
  | mapValue hx _ ih => exact .mapValue hx (ih h')
  | mapDefault _ ih => exact .mapDefault (ih h')
  | clo hf hx _ ih => exact .clo hf hx (ih h')
  | prop hf hx _ ih => exact .prop hf hx (ih h')

/-- A tuple of values that hold closures of lambdas of `C` only holds such closures. -/
theorem deepBy_tuple {C : List Param → Expr → Prop} {xs : List Value} (h : ∀ x ∈ xs, DeepBy C x) :
    DeepBy C (.TupleV xs) := fun ps b e hv => by
  cases hv with
  | tuple hx hu => exact h _ hx _ _ _ hu

/-- The closure of a lambda of `C` whose free variables have values that hold closures of lambdas of `C`
only holds such closures. -/
theorem deepBy_clo {C : List Param → Expr → Prop} {ps : List Param} {b : Expr} {tys : List TypeBinding}
    {vs : List Binding} (hc : C ps b)
    (h : ∀ y x, occurs_free y (.Lambda ps b) = true → lookup_var vs y = .Ok x → DeepBy C x) :
    DeepBy C (.ClosureV ps b (.Env tys vs)) := fun ps' b' e hv => by
  cases hv with
  | refl => exact hc
  | clo hy hx hu => exact h _ _ hy hx _ _ _ hu

theorem DeepBy.part {C : List Param → Expr → Prop} {v w : Value} (h : DeepBy C v) (hw : HeldIn v w) :
    DeepBy C w := fun ps b e hu => h ps b e (hw.trans hu)

end Inox.Joined
