/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.InputGraph
public import Inox.Joined.Foralls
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
# Lowering without function values

`FirstOrder` says of a signature that it lowers no function values, no uninterpreted functions, no
merges of maps, no operations on floating-point numbers and no typing symbols, and `ApplyOnly` that
it lowers none but the applications of function values to calls of dispatchers. `AppsOk` says that
the graph of the query answers these as the input applies them.
-/

namespace Inox.Joined
open Inox.Semantics Inox.Bridge Inox.Lowered
open Inox.Encoded (FunIn)

/-- The signature `S` lowers no function values but those that dispatchers apply (`LSig.apps`). -/
structure ApplyOnly (S : LSig) : Prop where
  tenv : S.tenv = []
  unints : ∀ f, S.unints f = none
  unintsT : ∀ f θ, S.unintsT f θ = none
  gfuns : ∀ f, S.gfuns f = none
  lams : ∀ c, S.lams c = none
  valKinds : ∀ t, S.valKinds t = []
  apptyp : ∀ g t, S.apptyp g t = false
  urefs : S.urefs = []
  merges : ∀ g kk, S.merges g kk = false
  consts : ∀ g, S.consts g = false
  fps : ∀ g, S.fps g = none
  nf : ∀ f, S.nf f = none
  tysI : ∀ t, S.tysI t = none
  typFns : S.typFns = []
  qfn : ∀ T, S.qfn T = none
  typs : ∀ t, S.typs t = false

/-- The signature `S` lowers first-order programs only. -/
structure FirstOrder (S : LSig) : Prop extends ApplyOnly S where
  apps : ∀ g, S.apps g = none

variable {Gs G : Graph} {O : Oracle} {Ps P : Program} {S : LSig} {C : Codes} {Cd : Vals}
  {CT : DCodes} {cd : Ty → Value → Int}

/-- The graph `G` answers the dispatchers of `S` with the lowering of the results of the applications
that they are lowered from, on the graph `Gs` and in the semantics, and gets stuck where these do. -/
structure AppsOk (Gs G : Graph) (O : Oracle) (Ps : Program) (S : LSig) (C : Codes) (Cd : Vals)
    (CT : DCodes) : Prop where
  ok : ∀ g ks k, S.apps g = some (ks, k) → ∀ w, Cd g w → ∀ j B, codesAt CT g C j = some B → B w →
    ∀ vs vs', Has S.kinds Cd (.tuple ks) (.TupleV vs) → VKs S.cmap C ks vs vs' CT →
      ∀ fuel r, fapply Gs O Ps fuel w vs = .Ok r → Has S.kinds Cd k r ∧
        ∃ r', VK S.cmap C k r r' CT ∧ ∃ gg, G g = some gg ∧ gg (.IntV j :: vs') = .Ok r'
  stuck : ∀ g ks k, S.apps g = some (ks, k) → ∀ w, Cd g w → ∀ j B, codesAt CT g C j = some B → B w →
    ∀ vs vs', Has S.kinds Cd (.tuple ks) (.TupleV vs) → VKs S.cmap C ks vs vs' CT →
      ∀ fuel, fapply Gs O Ps fuel w vs = .Stuck →
        ∃ gg, G g = some gg ∧ gg (.IntV j :: vs') = .Stuck
  sem : ∀ g ks k, S.apps g = some (ks, k) → ∀ w, Cd g w → ∀ j B, codesAt CT g C j = some B → B w →
    ∀ vs vs', Has S.kinds Cd (.tuple ks) (.TupleV vs) → VKs S.cmap C ks vs vs' CT →
      ∀ fuel r, apply O Ps true fuel w vs = .Ok r → Has S.kinds Cd k r ∧
        ∃ r', VK S.cmap C k r r' CT ∧ ∃ gg, G g = some gg ∧ gg (.IntV j :: vs') = .Ok r'

/-- Where there are no dispatchers, nothing is needed. -/
theorem FirstOrder.appsOk (hS : FirstOrder S) : AppsOk Gs G O Ps S C Cd CT where
  ok g _ _ h := by rw [hS.apps] at h; cases h
  stuck g _ _ h := by rw [hS.apps] at h; cases h
  sem g _ _ h := by rw [hS.apps] at h; cases h

end Inox.Joined
