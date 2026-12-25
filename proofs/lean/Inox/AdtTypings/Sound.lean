/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.AdtTypings.Check
public import Inox.Joined.Read
import all Inox.Semantics
import all Cpc.Logos
import all Cpc.LogosTerm
import all Cpc.Parser
import all Cpc.SmtEval
import all Cpc.SmtValueOrder
import all Logos.Parser.Core
import all Logos.Parser.Datatypes
import all Logos.Sexp

@[expose] public section


/-!
# The values of the variables have the types of the refinements read

Values that have the types of the query's variables, bound to them, have these types in the
environment of these variables (`adtOk_of_forall₂`).
-/

namespace Inox.AdtTypings
open Inox.Semantics Inox.Bridge Inox.Joined Logos

/-- A relation of the values to the types of the variables `Γ` relates the value and the type of
the first of them that is named `x`. -/
theorem forall₂_lookup {α β : Type} {P : α → β → Prop} :
    ∀ {Γ : List (Id × β)} {vs : List α} {x : Id} {T : β} {w : α},
      List.Forall₂ P vs (Γ.map Prod.snd) → Γ.lookup x = some T →
      ((Γ.map Prod.fst).zip vs).lookup x = some w → P w T
  | [], _, _, _, _, _, hT, _ => by cases hT
  | (y, U) :: Γ, v :: vs, x, T, w, .cons hvU h, hT, hw => by
    simp only [List.lookup_cons, List.map_cons, List.zip_cons_cons] at hT hw
    cases hxy : x == y
    · rw [hxy] at hT hw; exact forall₂_lookup h hT hw
    · rw [hxy] at hT hw
      simp only [Option.some.injEq] at hT hw; subst hT hw; exact hvU

/-- Values that have the types of the variables `Γ`, bound to them, have their types in the
environment of these variables. -/
theorem adtOk_of_forall₂ {O : Oracle} {P : Program} {Γ : List (Id × Ty)} {vs : List Value}
    {bs : List Binding} (h : List.Forall₂ (fun v T => O.DetC QEquiv.SQ (.has_type P (Env.Env [] []) v T) true)
      vs (Γ.map Prod.snd))
    (hbs : bind_all (Γ.map Prod.fst) vs = .Ok bs) : AdtOk O P Γ (Env.Env [] bs) :=
  fun _ _ _ hT hw => forall₂_lookup (P := fun v T => O.DetC QEquiv.SQ (.has_type P (Env.Env [] []) v T) true) h hT (Inox.Joined.bind_all_lookup hbs hw).1

end Inox.AdtTypings
