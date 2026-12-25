/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.SortClos
public import Inox.TypeSubst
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
# The types of fields that mention no type parameters

The fields of sorts that are used at refined type arguments, such as `List[{x : Int | 0 < x}]`, may be of
primitive types and of sorts without type arguments (`closedField`): their values are the same whatever the type
arguments are.
-/

namespace Inox.Encoded

open Inox.Semantics Inox.Bags Inox.Typing Inox.SetOps Inox.Local

/-- The typing at a type that mentions no type parameter is that in an environment of no types. -/
theorem sq_closed {Q : Program} {T : Ty} (hc : Inox.TypeSubst.dsubst Inox.TypeSubst.unitS T = T)
    (tys : List TypeBinding) (vars : List Binding) (v : Value) :
    QEquiv.SQ (.has_type Q (.Env tys vars) v T) (.has_type Q (.Env [] vars) v T) := by
  obtain ⟨ps, hps, hd⟩ := Inox.Equivalent.refl_type (Inox.Equivalent.TEq.self tys) Inox.Equivalent.Diag.nil T
  refine .inr (.step (.has_type (Inox.Equivalent.eqv_refl v) ⟨tys, [], vars, vars, [], rfl, rfl, ps, ?_,
    Inox.Equivalent.Rel.same hd fun x => Inox.Equivalent.lookup_refl vars x fun v _ => Inox.Equivalent.eqv_refl v⟩))
  show pair_type tys [] [] T T = some ps
  rw [(Inox.TypeSubst.free_all (tys1 := tys) (tys2 := []) _).2 T (Nat.lt_succ_self _) hc]
  exact hps

/-- Whether the type `t` of the kind `k` is a primitive type or a sort without type arguments. -/
def closedField (N : Names) : Ty → Kind → Bool
  | .IntegerType, .int | .BooleanType, .bool => true
  | .UnitType, .prim _ | .CharType, .prim _ | .RealType, .prim _ | .StringType, .prim _ | .BVType _ _, .prim _
  | .FPType _ _, .prim _ | .RoundingModeType, .prim _ => true
  | .ADTType s [], .adt _ => s != N.wbag
  | _, _ => false

theorem closedField_sound {N : Names} {t : Ty} {k : Kind} (h : closedField N t k = true) :
    (erase t = t ∧ (∀ σ, tsubst σ t = t) ∧ (∀ ks, substKind ks k = k) ∧ (∀ ts, t ≠ .TupleType ts) ∧
      encTy N t = t ∧ noBag N t = true) ∧ ∀ {O : Oracle}, O.Sound → ClosedTy O t := by
  have cl : ∀ {t : Ty}, tyClosed t = true → Inox.TypeSubst.dsubst Inox.TypeSubst.unitS t = t →
      ∀ {O : Oracle}, O.Sound → ClosedTy O t := fun h1 h2 _ hO =>
    ⟨fun tys => Inox.Local.resolve_closed hO tys h1, fun _ tys vars v => sq_closed h2 tys vars v⟩
  unfold closedField at h
  split at h
  case h_10 s s' =>
    have hs : s ≠ N.wbag := by simpa using h
    exact ⟨⟨rfl, fun _ => by simp only [tsubst, tsubsts], fun _ => by simp only [substKind], fun _ => by simp,
      by simp only [encTy, encTys], by simp only [noBag, noBags, Bool.and_true]; exact h⟩, cl rfl rfl⟩
  case h_11 => cases h
  all_goals exact ⟨⟨rfl, fun _ => by simp only [tsubst], fun _ => by simp only [substKind], fun _ => by simp,
    by simp only [encTy], rfl⟩, cl rfl rfl⟩

end Inox.Encoded
