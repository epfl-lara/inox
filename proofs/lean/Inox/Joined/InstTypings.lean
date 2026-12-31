/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.QuantTypings
public import Inox.Reached.CondAlls
import all Inox.FEval
import all Inox.Semantics

@[expose] public section


/-!
# The quantifiers of the query without the typings in their bodies

The query assumes the universal quantifiers `condAlls`. The solver assumes typings of applications in their
bodies, whose calls no step of the certificate gives a value. `CondAll.dropSyms` removes them (`dropLead`), and
the quantifier is assumed all the same (`CondAll.Ok.dropSyms`).
-/

namespace Inox.Bridge
open Inox.Semantics

/-- The quantifier `a` without the calls that its body assumes of the functions `ts`, which hold of every
value. -/
def CondAll.dropSyms (ts : List Id) (a : CondAll) : CondAll :=
  if ts.isEmpty then a else
    let b := Inox.Joined.dropLead ts 100 (a.ps.map Prod.fst) a.body
    if Inox.FMono.propForm a.body || Inox.FMono.propForm b then a else { a with body := b }

theorem CondAll.Ok.dropSyms [FunTyping] [FunCodes] {G : Graph} {O : Oracle} {P : Program} {D : List Data}
    {S : List Sig} {Γ : List (Id × Ty)} {vars : List Binding} (hO : O.Sound) {ts : List Id}
    (hts : ∀ g ∈ ts, ∀ v m, 1 ≤ m → fcall G O P m g [] [] [v] = .Ok (.BoolV true)) {a : CondAll}
    (h : a.Ok G O P D S Γ (.Env [] vars)) : (a.dropSyms ts).Ok G O P D S Γ (.Env [] vars) := by
  unfold CondAll.dropSyms
  split
  · exact h
  dsimp only
  split
  · exact h
  next hp =>
  simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at hp
  refine h.imp_right fun h => ?_
  rw [← h]
  have hids : param_ids (a.ps.map fun p => Param.Param p.1 p.2) = a.ps.map Prod.fst := by
    generalize a.ps = ps
    induction ps with
    | nil => rfl
    | cons p ps ih => simp only [List.map_cons, param_ids, ih]
  exact Inox.Joined.asmC_eventually hO (N := 1) hp.2 hp.1 fun us bs hb m hm =>
    Inox.Joined.dropLead_eval hO hts 100 _ _ a.body m hm fun y hy => by
      obtain ⟨v, hv⟩ := Inox.Closures.bind_all_bound _ _ hb y (by rw [hids]; exact hy)
      exact ⟨v, Inox.TypedTerms.lookup_append_ok hv⟩

end Inox.Bridge
