/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.TypedTerms.Query
public import Inox.Joined.Link
public import Inox.Joined.Names
public import Inox.Lowered.Eval
import all Inox.FEval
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
# The typed terms of a query that is linked to its input

The link gives each variable of the input the variable of the query that it is lowered to, and its
kind (`Link.ctx`): `qVars` are these variables. `qVarsTyped_low` proves that they have
values of their types where the link lowers the values of the variables of a solution of the input
(`EnvOk`).
-/

namespace Inox.TypedTerms

open Inox.Semantics Inox.Lowered Inox.Joined Inox.Bridge

/-- The variables among `xs`, each with its type, that `Γc` lowers to variables of the query, of the
types `Γ`: each is one of them, or the signed view of an unsigned bit-vector. -/
def lowVars (Γc : Id → Option (Expr × LK)) (Γ : List (Id × Ty)) (xs : List (Id × Ty)) : List QVar :=
  xs.filterMap fun (x, T) => match Γc x with
    | some (.Variable q, k) => (Γ.lookup q).map fun B => ⟨x, q, k, T, B, B⟩
    | some (.BVUnsignedToSigned (.Variable q), k) => match Γ.lookup q with
      | some (.BVType s w) => some ⟨x, q, k, T, .BVType s w, .BVType true w⟩
      | _ => none
    | _ => none

/-- The variables of the input `R`, with the types that they have there. -/
def inputVars (R : InputRead) : List (Id × Ty) :=
  R.vars.filterMap fun (x, _) => (R.vars.lookup x).map fun T => (x, R.tyOf x T)

/-- The variables of the input `R` that the link `L` lowers to variables of the query, of the types
`Γ`. -/
def qVars (R : InputRead) (L : Link) (Γ : List (Id × Ty)) : List QVar :=
  lowVars (L.ctx R) Γ (inputVars R)

theorem lookup_tyOf (R : InputRead) (x : Id) (T : Ty) : ∀ {xs : List (Id × Ty)},
    xs.lookup x = some T → (xs.map fun p => (p.1, R.tyOf p.1 p.2)).lookup x = some (R.tyOf x T)
  | (y, U) :: xs, h => by
    simp only [List.map_cons, List.lookup_cons] at h ⊢
    split at h
    · next hy => cases h; rw [beq_iff_eq.mp hy]
    · exact lookup_tyOf R x T h

variable [FunTyping] [FunCodes]

/-- Where `E` gives the variables `xs` values of their types, those of the query that `Γc` lowers
them to have the lowerings of these. -/
theorem qVarsTyped_low {D : List Data} {G : Graph} {O : Oracle} {P Ps : Program}
    {K : CMap} {C : Codes} {CT : DCodes} {N : Id → List Ty → Option (Id × List LK)}
    {Cd : Vals} {n : Int} {Γ : List (Id × Ty)} {Γc : Id → Option (Expr × LK)}
    {E bs' : List Binding} {xs : List (Id × Ty)}
    (hEnv : EnvOk G O P K C N Cd n Γc (.Env [] E) (.Env [] bs') CT)
    (hxs : ∀ p ∈ xs, ∃ v, lookup_var E p.1 = .Ok v ∧ O.has_type Ps (.Env [] E) v p.2 = true)
    (hV : ∀ q A, Γ.lookup q = some A → ∃ w, lookup_var bs' q = .Ok w ∧ HasV D w A) :
    QVarsTyped D O Ps K C CT Γ E (.Env [] bs') (lowVars Γc Γ xs) := by
  intro c hc
  obtain ⟨⟨x, T⟩, hm, hc⟩ := List.mem_filterMap.mp hc
  obtain ⟨v, hx, hv⟩ := hxs _ hm
  simp only at hc hx hv
  split at hc
  · next q k hctx =>
    obtain ⟨B, hB, rfl⟩ := Option.map_eq_some_iff.mp hc
    obtain ⟨v0, hx0, -, v', hvk, hfe⟩ := hEnv x _ _ hctx
    obtain ⟨u, hu, hA⟩ := hV q B hB
    have hy := hfe n (Int.le_refl _)
    rw [fevalA] at hy
    simp only [env_vars] at hy
    rw [hu] at hy
    cases hy
    simp only [env_vars] at hx0
    rw [hx] at hx0
    cases hx0
    exact ⟨hB, v, _, _, hx, hu, rfl, hA, ⟨hv, vk_all hvk⟩, hvk⟩
  · next q k hctx =>
    split at hc
    · next s w hB =>
      cases hc
      obtain ⟨v0, hx0, -, v', hvk, hfe⟩ := hEnv x _ _ hctx
      obtain ⟨u, hu, hA⟩ := hV q _ hB
      have hy := hfe n (Int.le_refl _)
      rw [fevalA, fevalA] at hy
      simp only [env_vars] at hy
      rw [hu] at hy
      simp only [env_vars] at hx0
      rw [hx] at hx0
      cases hx0
      cases u with
      | BVV s' w' x' =>
        obtain ⟨rfl, rfl, h⟩ := hA
        cases s' <;> cases hy
        exact ⟨hB, v, .BVV true w' x', .BVV false w' x', hx, hu, rfl, ⟨rfl, rfl, h⟩, ⟨hv, vk_all hvk⟩, hvk⟩
      | _ => cases hy
    · cases hc
  · cases hc

omit [FunCodes] in
/-- A solution of an input gives its variables values of their types. -/
theorem inputVars_typed {O : Oracle} {R : InputRead} {vs : List Value} {bs : List Binding}
    (hsol : InputSolution O R vs) (hbs : bind_all (R.vars.map Prod.fst) vs = .Ok bs) :
    ∀ p ∈ inputVars R, ∃ v, lookup_var bs p.1 = .Ok v ∧
      O.has_type R.program (.Env [] bs) v p.2 = true := by
  intro p hp
  obtain ⟨⟨x, T0⟩, -, hp⟩ := List.mem_filterMap.mp hp
  obtain ⟨T, hT, rfl⟩ := Option.map_eq_some_iff.mp hp
  exact bind_lookup_typed
    (Q := fun v T => O.has_type R.program (.Env [] bs) v T = true)
    (R.vars.map fun p => (p.1, R.tyOf p.1 p.2)) vs bs (by rw [List.map_map]; exact hbs)
    (by
      rw [List.map_map]
      refine hsol.1.imp fun {v T} h => ?_
      rw [bindsOf_eq hbs] at h
      rcases h with ⟨-, h, -⟩ | ⟨h, -⟩ <;> exact h) x (R.tyOf x T)
    (lookup_tyOf R x T hT)

end Inox.TypedTerms
