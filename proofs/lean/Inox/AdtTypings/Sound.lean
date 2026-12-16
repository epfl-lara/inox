/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.AdtTypings.Check
import Inox.TypedSolutions.Sound

/-!
# The typed solutions have the types of the refinements read

The values of the query's variables of a typed solution (`Inox.TypedSolutions.Typed`) have their
types in the program with the refinements of the input through the link, in the environment of
these variables (`adtOk_of_forall₂`, `adtOk_of_typed`). At the link that the certificate chooses,
these are the refinements that the certificate gives (`adtOk_of_typedA`).
-/

namespace Inox.AdtTypings
open Inox.Semantics Inox.Bridge Inox.Joined Inox.TypedSolutions Logos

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
  fun _ _ _ hT hw => forall₂_lookup (P := fun v T => O.DetC QEquiv.SQ (.has_type P (Env.Env [] []) v T) true) h hT (bind_all_lookup hbs hw).1

/-- The values of a typed solution have their types in the program with the refinements of the
input through the link, in the environment of the query's variables. -/
theorem adtOk_of_typed {G : Graph} {O : Oracle} (hO : O.Sound) {R : InputRead} {r : TermSteps}
    {L : Link} {extra : List FunDef} {fe : FunctionEquality} {vs : List Value} {bs : List Binding}
    (hTW : O.TypingWF (progT R r L extra fe)) (hT : Inox.TypedSolutions.Typed G O R r L extra fe vs)
    (hbs : bind_all ((varsR r).map Prod.fst) vs = .Ok bs) :
    AdtOk O (progT R r L extra fe) (varsR r) (Env.Env [] bs) :=
  adtOk_of_forall₂ (hT.1.imp fun _ _ h => hTW.det hO h) hbs

/-- At the link that the certificate chooses, the values of a typed solution have their types in
the program with the refinements that the certificate gives (`srcAdtRefs`). -/
theorem adtOk_of_typedA {G : Graph} {O : Oracle} (hO : O.Sound) {certificate : Sexp}
    {checked : Checked} {R : InputRead} {r : TermSteps} {extra : List FunDef}
    {fe : FunctionEquality} {vs : List Value} {bs : List Binding}
    (hin : readInput certificate = .ok R)
    (hTW : O.TypingWF (progA certificate checked r extra fe))
    (hT : Inox.TypedSolutions.Typed G O R r (Link.choose certificate checked R r) extra fe vs)
    (hbs : bind_all ((varsR r).map Prod.fst) vs = .Ok bs) :
    AdtOk O (progA certificate checked r extra fe) (varsR r) (Env.Env [] bs) := by
  rw [progA_eq hin] at hTW ⊢
  exact adtOk_of_typed hO hTW hT hbs

/-- Values that have the non-function types of the variables `Γ`, bound to them, satisfy `AdtOkNF`
in the environment of these variables. -/
theorem adtOkNF_of_forall₂ {O : Oracle} {P : Program} {Γ : List (Id × Ty)} {vs : List Value}
    {bs : List Binding}
    (h : List.Forall₂ (fun v T => (∀ As B, T ≠ .FunctionType As B) →
      O.DetC QEquiv.SQ (.has_type P (Env.Env [] []) v T) true) vs (Γ.map Prod.snd))
    (hbs : bind_all (Γ.map Prod.fst) vs = .Ok bs) : AdtOkNF O P Γ (Env.Env [] bs) :=
  fun _ _ _ hT hw =>
    forall₂_lookup
      (P := fun v T => (∀ As B, T ≠ .FunctionType As B) →
        O.DetC QEquiv.SQ (.has_type P (Env.Env [] []) v T) true)
      h hT (bind_all_lookup hbs hw).1

/-- Values satisfying `NonFunTyped`, bound to the variables `Γ`, satisfy `AdtOkNF` in the
environment of these variables. -/
theorem adtOkNF_of_nonFunTyped {O : Oracle} {P : Program} {Γ : List (Id × Ty)} {vs : List Value}
    {bs : List Binding} (h : NonFunTyped O P Γ vs)
    (hbs : bind_all (Γ.map Prod.fst) vs = .Ok bs) : AdtOkNF O P Γ (Env.Env [] bs) :=
  adtOkNF_of_forall₂ h hbs

/-- The values of a `TypedNF` solution satisfy `AdtOkNF` in the program with the refinements of
the input through the link, in the environment of the query's variables. -/
theorem adtOkNF_of_typedNF {G : Graph} {O : Oracle} (hO : O.Sound) {R : InputRead} {r : TermSteps}
    {L : Link} {extra : List FunDef} {fe : FunctionEquality} {vs : List Value} {bs : List Binding}
    (hTW : O.TypingWF (progT R r L extra fe))
    (hT : Inox.TypedSolutions.TypedNF G O R r L extra fe vs)
    (hbs : bind_all ((varsR r).map Prod.fst) vs = .Ok bs) :
    AdtOkNF O (progT R r L extra fe) (varsR r) (Env.Env [] bs) :=
  adtOkNF_of_forall₂ (hT.1.imp fun _ _ h hnf => hTW.det hO (q := .has_type _ _ _ _) (h hnf)) hbs

/-- At the link that the certificate chooses, the values of a `TypedNF` solution satisfy `AdtOkNF`
in the program with the refinements that the certificate gives (`srcAdtRefs`). -/
theorem adtOkNF_of_typedNFA {G : Graph} {O : Oracle} (hO : O.Sound) {certificate : Sexp}
    {checked : Checked} {R : InputRead} {r : TermSteps} {extra : List FunDef}
    {fe : FunctionEquality} {vs : List Value} {bs : List Binding}
    (hin : readInput certificate = .ok R)
    (hTW : O.TypingWF (progA certificate checked r extra fe))
    (hT : Inox.TypedSolutions.TypedNF G O R r (Link.choose certificate checked R r) extra fe vs)
    (hbs : bind_all ((varsR r).map Prod.fst) vs = .Ok bs) :
    AdtOkNF O (progA certificate checked r extra fe) (varsR r) (Env.Env [] bs) := by
  rw [progA_eq hin] at hTW ⊢
  exact adtOkNF_of_typedNF hO hTW hT hbs

end Inox.AdtTypings
