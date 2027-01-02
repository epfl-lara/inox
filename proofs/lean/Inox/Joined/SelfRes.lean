/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.ExtTypes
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
# Types of function values that needn't terminate and are the same as themselves

A function value of a type of `ByResults.looses` may fail at some arguments. Where the classes go by results, it is
the same as itself as a function if evaluation alone says so: it takes arguments that are the same as functions to
results that are, where these are the same as functions exactly if they have the same results. This is so at the types
of `selfResTy` (`perS_self`): of first-order types, functions, tuples, and datatypes that hold such values, which may come
back to themselves through the results of functions.
-/

namespace Inox.Joined

open Inox.Semantics

/-- What a value of `T` is the same as itself as a function by (`up`), or the results of two that are the same as
functions are the same by, with the direction at each type: at a type of functions, where `up` those of function
values that needn't terminate, the parameters in the other direction and the result; at a tuple or a datatype without
an equality of its own, the types of the components or fields; and nothing at a first-order type. -/
def selfParts (lo : List Ty) (cs : List Constructor) (ss : List ADTSort) (up : Bool) (T : Ty) : Option (List (Bool × Ty)) :=
  if foTy ss (foSorts cs ss) T && foKeys cs ss T then some [] else match T with
  | .FunctionType Ts U =>
    if !up || looseUp lo (.FunctionType Ts U) then some ((up, U) :: Ts.map ((!up), ·)) else none
  | .TupleType Ts => some (Ts.map (up, ·))
  | .ADTType s tps => if sortEq ss s then none else some ((fieldTysOf cs ss (.ADTType s tps)).map (up, ·))
  | _ => none

/-- Whether `p` is one of `Gs`. -/
def amongParts (Gs : List (Bool × Ty)) (p : Bool × Ty) : Bool := Gs.any fun q => p.1 == q.1 && tyBeq p.2 q.2

/-- `Gs` with the parts `new` of its types that aren't among them, and with theirs, `n` deep. -/
def selfClose (lo : List Ty) (cs : List Constructor) (ss : List ADTSort) : Nat → List (Bool × Ty) → List (Bool × Ty) →
    List (Bool × Ty)
  | 0, Gs, _ => Gs
  | n + 1, Gs, new =>
    let new := new.foldl (fun l p => if amongParts Gs p || amongParts l p then l else l ++ [p]) []
    if new.isEmpty then Gs else
      selfClose lo cs ss n (Gs ++ new) (new.flatMap fun p => (selfParts lo cs ss p.1 p.2).getD [])

/-- Whether the types of `Gs` have parts, all of them among `Gs`. -/
def selfClosed (lo : List Ty) (cs : List Constructor) (ss : List ADTSort) (Gs : List (Bool × Ty)) : Bool :=
  Gs.all fun p => match selfParts lo cs ss p.1 p.2 with
    | some l => l.all (amongParts Gs)
    | none => false

/-- Whether every function value of the type `T` that type checks is the same as itself as a function (`up`),
or two that are the same as functions have the same results (`perS_sameRes`): function values that needn't
terminate, of `looseUp`, take arguments of types of the second sort to results of the first, and the others
take those of the first to results of the second. The parts of `T` that are no functions, tuples nor datatypes
without an equality of their own are first-order. A datatype may come back to itself, also through the result of a
function, as a stream does: the types are of a set that is closed under their parts (`selfClosed`). -/
def selfResTy (lo : List Ty) (cs : List Constructor) (ss : List ADTSort) (up : Bool) (T : Ty) : Bool :=
  let Gs := selfClose lo cs ss 100 [] [(up, T)]
  amongParts Gs (up, T) && selfClosed lo cs ss Gs

theorem mem_of_amongParts {Gs : List (Bool × Ty)} {p : Bool × Ty} (h : amongParts Gs p = true) : p ∈ Gs := by
  obtain ⟨⟨u, T⟩, hG, h⟩ := List.any_eq_true.mp h
  obtain ⟨u', T'⟩ := p
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  rw [h.1, tyBeq_eq _ _ h.2]
  exact hG

/-- The types of `selfResTy` are of a set that is closed under their parts. -/
theorem selfResTy_closed {lo : List Ty} {cs : List Constructor} {ss : List ADTSort} {up : Bool} {T : Ty}
    (h : selfResTy lo cs ss up T = true) : ∃ G : Bool → Ty → Prop, G up T ∧
      ∀ {u U}, G u U → ∃ l, selfParts lo cs ss u U = some l ∧ ∀ p ∈ l, G p.1 p.2 := by
  simp only [selfResTy, Bool.and_eq_true] at h
  obtain ⟨hT, h⟩ := h
  generalize selfClose lo cs ss 100 [] [(up, T)] = Gs at hT h
  refine ⟨fun u U => (u, U) ∈ Gs, mem_of_amongParts hT, fun {u U} hU => ?_⟩
  have h := List.all_eq_true.mp h _ hU
  dsimp only at h
  split at h
  · next l hl => exact ⟨l, hl, fun p hp => mem_of_amongParts (List.all_eq_true.mp h p hp)⟩
  · cases h

/-- Whether `T` is a type of functions whose function values needn't terminate, and are the same as themselves as
functions (`selfResTy`). -/
def selfFn (lo : List Ty) (cs : List Constructor) (ss : List ADTSort) : Ty → Bool
  | .FunctionType Ts U => selfResTy lo cs ss true (.FunctionType Ts U)
  | _ => false

theorem selfFn_res {lo : List Ty} {cs : List Constructor} {ss : List ADTSort} {T : Ty} (h : selfFn lo cs ss T = true) :
    selfResTy lo cs ss true T = true := by
  cases T <;> simp only [selfFn, Bool.false_eq_true] at h
  exact h

/-- `lo` with the types of functions whose function values needn't terminate either where every function value of `T`
is to be the same as itself as a function (`selfFn`), found in `n` steps. -/
def looseFor (cs : List Constructor) (ss : List ADTSort) (T : Ty) : Nat → List Ty → List Ty
  | 0, lo => lo
  | n + 1, lo =>
    let new := (selfClose lo cs ss 100 [] [(true, T)]).filterMap fun (up, U) => match U with
      | .FunctionType _ _ => if up && !looseUp lo U then some U else none
      | _ => none
    if new.isEmpty then lo else looseFor cs ss T n (lo ++ new)

theorem selfFn_loose {lo : List Ty} {cs : List Constructor} {ss : List ADTSort} {T : Ty}
    (h : selfFn lo cs ss T = true) : looseUp lo T = true := by
  cases T <;> simp only [selfFn, Bool.false_eq_true] at h
  obtain ⟨G, hT, hG⟩ := selfResTy_closed h
  obtain ⟨l, hl, -⟩ := hG hT
  simp only [selfParts, foTy, Bool.false_and, Bool.false_eq_true, ite_false, Bool.not_true, Bool.false_or] at hl
  split at hl
  · assumption
  · cases hl

end Inox.Joined
