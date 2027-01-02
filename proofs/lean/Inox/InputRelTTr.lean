/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.InputRelEval
public import Inox.InputRelTruth
import all Inox.FEval
import all Inox.Semantics
import all Inox.InputRel
import all Inox.InputRelSim
import all Inox.InputRelTr
import all Inox.InputRelRefl
import all Inox.InputRelTruth
import all Inox.InputNormEval
import all Inox.InputNormTruth
import all Inox.InputEval

@[expose] public section

/-!
# Translations of propositions up to the relation of values

`TTrR` is `TTr` for `TSimR`: a translation of propositions built of steps whose truth is
simulated, between related programs. Besides the steps of `TTr`, an extensional comparison may be
translated into itself (`ExtR`). `ttrR_sim` gives the simulation at every fuel; every proposition
is translated into itself (`ttrR_refl`) where the quantifiers relate to themselves.
-/

namespace Inox.InputNorm
open Inox.Semantics Inox.InputEval

section
variable (R : Expr → Expr → Prop) (As As' : Asm) (O : Oracle) (P P' : Program)

/-- A translation of propositions, built of steps whose truth is simulated. -/
inductive TTrR : Expr → Expr → Prop where
  | leaf {a a' : Expr} (ha : truthForm a = false) (ha' : truthForm a' = false)
      (h : TrR R As As' O P P' a a') : TTrR a a'
  | forall_ {ps : List Param} {b b' : Expr} (h : FaR R As As' ps b b') :
      TTrR (.Forall ps b) (.Forall ps b')
  | and_ {es es' : List Expr} (hs : es.length = es'.length) (ht : ∀ p ∈ es.zip es', TTrR p.1 p.2) :
      TTrR (.PropAnd es) (.PropAnd es')
  | or_ {es es' : List Expr} (hs : es.length = es'.length) (ht : ∀ p ∈ es.zip es', TTrR p.1 p.2) :
      TTrR (.PropOr es) (.PropOr es')
  | not_ {a a' : Expr} (h : TTrR a a') : TTrR (.PropNot a) (.PropNot a')
  | implies {a a' b b' : Expr} (h1 : TTrR a a') (h2 : TTrR b b') :
      TTrR (.PropImplies a b) (.PropImplies a' b')
  | equals {a a' b b' : Expr} (h1 : TTrR a a') (h2 : TTrR b b') :
      TTrR (.PropEquals a b) (.PropEquals a' b')
  | if_ {i i' a a' b b' : Expr} (h0 : TTrR i i') (h1 : TTrR a a') (h2 : TTrR b b') :
      TTrR (.PropIf i a b) (.PropIf i' a' b')
  | extEquals (hN : RespR R O P P') {a a' b b' : Expr} (ha : TrR R As As' O P P' a a')
      (hb : TrR R As As' O P P' b b') (hag : ExtAgree As O P a b) :
      TTrR (.ExtEquals a b) (.Equals a' b')
  | extMember (hN : RespR R O P P') {e e' t t' : Expr} (he : TrR R As As' O P P' e e')
      (ht : TrR R As As' O P P' t t') (hag : ExtMemAgree As O P e t) :
      TTrR (.ExtElementOfSet e t) (.ElementOfSet e' t')
  | extSubset (hN : RespR R O P P') {a a' b b' : Expr} (ha : TrR R As As' O P P' a a')
      (hb : TrR R As As' O P P' b b') (hag : ExtSubAgree As O P a b) :
      TTrR (.ExtSubsetOf a b) (.SubsetOf a' b')
  | extEqualsSelf (hX : ExtR R O P P') {a a' b b' : Expr} (ha : TrR R As As' O P P' a a')
      (hb : TrR R As As' O P P' b b') : TTrR (.ExtEquals a b) (.ExtEquals a' b')
  | extMemberSelf (hX : ExtR R O P P') {e e' t t' : Expr} (he : TrR R As As' O P P' e e')
      (ht : TrR R As As' O P P' t t') : TTrR (.ExtElementOfSet e t) (.ExtElementOfSet e' t')
  | extSubsetSelf (hX : ExtR R O P P') {a a' b b' : Expr} (ha : TrR R As As' O P P' a a')
      (hb : TrR R As As' O P P' b b') : TTrR (.ExtSubsetOf a b) (.ExtSubsetOf a' b')
  /-- A refinement of the truth of the translation, in the target program. -/
  | ref {a a' a'' : Expr} (h : TTrR a a') (hr : TRef As' O P' a' a'') : TTrR a a''

end

section
variable {R : Expr → Expr → Prop} {As As' : Asm} {O : Oracle} {P P' : Program}

theorem ttrR_sim_at {n : Int} (hP : ProgR R P P') (hI : InvsBoolP P) (hG : ∀ b b', R b b' → TrR R As As' O P P' b b')
    (hT : 0 < n → TBodiesR R As As' O P P' (n - 1)) {a a' : Expr}
    (h : TTrR R As As' O P P' a a') : TSimR R As As' O P P' n a a' := by
  induction h with
  | leaf ha ha' h => exact rtsim_leaf ha ha' (trR_sim hP hI hG h n) hT
  | forall_ h => exact rtsim_Forall h
  | and_ hs _ ih => exact rtsim_PropAnd (trs_of_zip hs ih (fun _ _ h => h))
  | or_ hs _ ih => exact rtsim_PropOr (trs_of_zip hs ih (fun _ _ h => h))
  | not_ _ ih => exact rtsim_PropNot ih
  | implies _ _ ih1 ih2 => exact rtsim_PropImplies ih1 ih2
  | equals _ _ ih1 ih2 => exact rtsim_PropEquals ih1 ih2
  | if_ _ _ _ ih0 ih1 ih2 => exact rtsim_PropIf ih0 ih1 ih2
  | extEquals hN ha hb hag =>
    exact rtsim_ExtEquals hN (trR_sim hP hI hG ha n) (trR_sim hP hI hG hb n) hag
  | extMember hN he ht hag =>
    exact rtsim_ExtElementOfSet hN (trR_sim hP hI hG he n) (trR_sim hP hI hG ht n) hag
  | extSubset hN ha hb hag =>
    exact rtsim_ExtSubsetOf hN (trR_sim hP hI hG ha n) (trR_sim hP hI hG hb n) hag
  | extEqualsSelf hX ha hb =>
    exact rtsim_ExtEquals_self hX (trR_sim hP hI hG ha n) (trR_sim hP hI hG hb n)
  | extMemberSelf hX he ht =>
    exact rtsim_ExtElementOfSet_self hX (trR_sim hP hI hG he n) (trR_sim hP hI hG ht n)
  | extSubsetSelf hX ha hb =>
    exact rtsim_ExtSubsetOf_self hX (trR_sim hP hI hG ha n) (trR_sim hP hI hG hb n)
  | ref _ hr ih => exact fun env env' b he hb => hr _ _ _ (ih env env' b he hb)

/-- Where related bodies are translated into each other, and related propositions that values
hold are translated as propositions into each other, every translation of propositions is
simulated at every fuel. -/
theorem ttrR_sim (hP : ProgR R P P') (hI : InvsBoolP P) (hG : ∀ b b', R b b' → TrR R As As' O P P' b b')
    (hGT : ∀ t t', R t t' → Inox.FMono.propForm t = true →
      Inox.FMono.propForm t' = true ∧ TTrR R As As' O P P' t t')
    {a a' : Expr} (h : TTrR R As As' O P P' a a') (n : Int) : TSimR R As As' O P P' n a a' := by
  have hB : ∀ k : Nat, ∀ n : Int, n.toNat = k → TBodiesR R As As' O P P' n := by
    intro k
    induction k using Nat.strongRecOn with
    | _ k ih =>
      intro n hn t t' ht hp
      obtain ⟨hp', htt⟩ := hGT t t' ht hp
      exact ⟨hp', ttrR_sim_at hP hI hG (fun _ => ih _ (by omega) _ rfl) htt⟩
  exact ttrR_sim_at hP hI hG (fun _ => hB _ _ rfl) h

theorem ttcongR_PropAnd {es es' : List Expr} (h : Trs (TTrR R As As' O P P') es es') :
    TTrR R As As' O P P' (.PropAnd es) (.PropAnd es') :=
  TTrR.and_ (trs_length h) (trs_zip h)

theorem ttcongR_PropOr {es es' : List Expr} (h : Trs (TTrR R As As' O P P') es es') :
    TTrR R As As' O P P' (.PropOr es) (.PropOr es') :=
  TTrR.or_ (trs_length h) (trs_zip h)

end
end Inox.InputNorm
