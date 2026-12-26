/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.Adm
public import Inox.Joined.TypedOfTcva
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
# `AdmA` descends through data

`descends_admA`: `AdmA` holds of the parts of the values that it holds of, so `typed_of_tcva` and `typed_of_ranked`
can carry it. `AdmA.admitted`: at a type of functions, it is that the closure is admitted.
-/

namespace Inox.Joined

open Inox.Semantics

variable {O : Oracle} {P : Program}

/-- `AdmA` holds of the parts of the values it holds of. -/
theorem descends_admA {A : Ask} : Descends P (AdmA A O P) where
  tuple h := by cases h with
    | base h => simp [baseV] at h
    | tuple _ h => exact h
  adt h hF := by cases h with
    | base h => simp [baseV] at h
    | adt hF' h _ => rw [hF] at hF'; cases hF'; exact h
  set h := by cases h with
    | base h => simp [baseV] at h
    | set h => exact h
  bag h := by cases h with
    | base h => simp [baseV] at h
    | bag h => exact h
  map h := by cases h with
    | base h => simp [baseV] at h
    | map hk hv hd => exact ⟨fun a c hm => ⟨hk a c hm, hv a c hm⟩, hd⟩

/-- `AdmA` at a type of functions: the closure is admitted. -/
theorem AdmA.admitted {A : Ask} {Ts : List Ty} {U : Ty} {f : Value} (h : AdmA A O P (.FunctionType Ts U) f) :
    Inox.Semantics.admitted O P (.FunctionType Ts U) f = true := by
  cases h with
  | base h => simp [baseV] at h
  | fn h => exact h

end Inox.Joined
