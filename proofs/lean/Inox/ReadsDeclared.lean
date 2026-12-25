/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Semantics
import all Inox.Semantics

@[expose] public section


/-!
# The declared types of the parameters that a body reads

`value-checks` asks that the types of the parameters that the body of a closure reads are of the
sorts of the program (`reads-declared`).
-/

namespace Inox.Semantics

variable {ss : List ADTSort} {e : Expr}

/-- What `reads-declared` says. -/
theorem reads_declared_iff : ∀ {ps : List Param}, reads_declared ss ps e = true ↔
    ∀ x t, Param.Param x t ∈ ps → occurs_free x e = true → declared_type ss t = true
  | [] => by simp [reads_declared]
  | .Param y u :: ps => by
    simp only [reads_declared, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
      reads_declared_iff (ps := ps), List.mem_cons, Param.Param.injEq]
    constructor
    · rintro ⟨h, hr⟩ x t (⟨rfl, rfl⟩ | hm) hx
      · exact h.resolve_left (by simp [hx])
      · exact hr x t hm hx
    · refine fun h => ⟨?_, fun x t hm => h x t (.inr hm)⟩
      cases hy : occurs_free y e with
      | false => exact .inl rfl
      | true => exact .inr (h y u (.inl ⟨rfl, rfl⟩) hy)

/-- A body that reads no variable reads parameters of declared types. -/
theorem reads_declared_of_closed (h : ∀ x, occurs_free x e = false) (ps : List Param) :
    reads_declared ss ps e = true :=
  reads_declared_iff.mpr fun x _ _ hx => by simp [h x] at hx

/-- Parameters of declared types are so where a body reads them. -/
theorem reads_declared_of_declared : ∀ {ps : List Param}, declared_params ss ps = true →
    reads_declared ss ps e = true
  | [], _ => rfl
  | .Param _ _ :: _, h => by
    simp only [declared_params, Bool.and_eq_true] at h
    simp only [reads_declared, h.1, Bool.or_true, Bool.true_and]
    exact reads_declared_of_declared h.2

/-- The type of a parameter is among the types of the parameters. -/
theorem mem_param_types {x : Id} {t : Ty} : ∀ {ps : List Param}, Param.Param x t ∈ ps →
    t ∈ param_types ps
  | .Param _ _ :: _, h => by
    simp only [param_types, List.mem_cons]
    rcases List.mem_cons.mp h with h | h
    · cases h; exact .inl rfl
    · exact .inr (mem_param_types h)

end Inox.Semantics
