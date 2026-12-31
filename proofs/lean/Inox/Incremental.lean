/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Entailed
import all Cpc.Logos
import all Cpc.LogosTerm
import all Cpc.Parser
import all Cpc.SmtEval
import all Cpc.SmtModelDefs
import all Cpc.SmtValueOrder
import all Logos.Parser.Core
import all Logos.Parser.Datatypes
import all Logos.Sexp

@[expose] public section

/-!
# Caches of the entailment that grow

`refuteCache C K` numbers the subterms of the clauses `C` and of the literals `K`, and propagates
the values that they give, from nothing. A check that asks entailments of each fact of a list,
from the clauses before it, built that cache anew for each fact, over clauses whose number grows
with the facts. `RCache.extend c K` adds the literals `K` to the cache `c` instead: their subterms
are added to its table, their roots given their values, and the values propagated from those that
the cache has. What it checks of the new nodes (`okWith`) is what `RCache.entails` checks of the
nodes of the fact that it asks, and `RCache.extend_sound` shows that the values of the cache hold
in the models of its literals. `entailCacheR` asks entailments of any cache, and
`entailCacheR_sound` shows that what it gives holds where the cache is sound.
-/

namespace Inox

open Eo
open SmtEval
open Smtm
open Inox.Fresh
open Inox.Extend

namespace Refute

/-- The cache `c` with the literals `K`: their subterms added to its table, their roots given
their values, and the values propagated. -/
def RCache.extend (c : RCache) (K : List (SmtTerm × Bool)) : RCache :=
  let r := c.B.addAll (K.map (·.1))
  let n := c.B.nodes.size
  let X := r.1.nodes.extract n r.1.nodes.size
  let T := c.B.nodes ++ X
  let P : Adj := ⟨addParents T n c.P.P, r.1.excl⟩
  { B := { r.1 with nodes := T }, P
    s := propagate T P (fuelOf T) (assignRoots T (extState c.s n X.size) (r.2.zip K))
    ok := c.ok && okWith r.1.tys T n }

theorem size_extState (s : PState) (n k : Nat) : (extState s n k).V.size = s.V.size + k := by
  simp [extState]

/-- The values of the cache `c` with the literals `K` hold in the models of the literals, where
those of `c` do. -/
theorem RCache.extend_sound (hty : LogosTyping) {M : SmtModel} (hwf : model_wf M) {c : RCache}
    (hc : c.Sound M) {K : List (SmtTerm × Bool)} (hK : KSound M K) : (c.extend K).Sound M := by
  intro hok
  simp only [RCache.extend, Bool.and_eq_true] at hok
  obtain ⟨hok, hX⟩ := hok
  obtain ⟨hT, hs, hsz⟩ := hc hok
  rw [okWith_eq] at hX
  have hT' := wf_append hT hX
  refine ⟨hT', propagate_sound hty hwf hT' _ _ (assignRoots_sound _
    (extState_sound hs hsz _ _) (fun q hq => hK q.2 (List.of_mem_zip hq).2)), ?_⟩
  simp only [RCache.extend]
  rw [size_propagate, size_assignRoots, size_extState, hsz, Array.size_append]

end Refute

/-- The entailments of the cache `rc`, as `entailCache` asks them of the cache that it builds. -/
def entailCacheR (eqs : List Equation) (rc : Thunk Refute.RCache) : EntailCache :=
  let baseK : Thunk (List (SmtTerm × Bool)) :=
    Thunk.mk fun _ => Refute.litsFrom rc.get.B.nodes #[] rc.get.s.V
  { eqs, nodes := rc, baseK, baseM := Thunk.mk fun _ => litMap baseK.get
    baseClash := Thunk.mk fun _ =>
      rc.get.ok && clash (Refute.atomLits rc.get.B.nodes rc.get.s.V) }

/-- What `entailCacheR` gives holds where the cache is sound, in the models of the defining
equations `eqs`. -/
theorem entailCacheR_sound (hty : LogosTyping) {eqs : List Equation} {M : SmtModel}
    (hM : Good eqs M) (hwf : model_wf M) {rc : Thunk Refute.RCache} (hrc : rc.get.Sound M)
    {φ : SmtTerm} (h : (entailCacheR eqs rc).entailedBy φ = true) :
    __smtx_model_eval M φ = SmtValue.Boolean true := by
  simp only [EntailCache.entailedBy, entailCacheR, refutedBy, Thunk.get, Bool.or_eq_true,
    Bool.and_eq_true] at h
  rcases h with h | h
  · exact Refute.RCache.entails_sound hty hwf hrc (fun hok T V hV hl =>
      verifyD_sound hty hM hwf φ rfl (Refute.litsFrom_sound hV _)
        (Refute.litsFrom_sound (hrc hok).2.1.1 _) (by rwa [leafD_eq] at hl))
      (fun _ _ _ hT => leafClash_false hty hwf hT) (fun _ _ _ hT => leafClash_false hty hwf hT) h
  · exact (clash_false hty hM hwf (Refute.atomLits_sound (hrc h.1).2.1.1) h.2).elim

end Inox
