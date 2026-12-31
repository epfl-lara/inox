/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Rules.LamRule
public import Inox.Joined.BodyVal
import all Cpc.Logos
import all Cpc.LogosTerm
import all Cpc.Parser
import all Cpc.SmtEval
import all Cpc.SmtModelDefs
import all Cpc.SmtValueOrder
import all Logos.Parser.Core
import all Logos.Parser.Datatypes
import all Logos.Sexp
import all Inox.Semantics

@[expose] public section


/-!
# The unfoldings of lambdas under the guards that these state themselves

Where bodies may fail, Inox states the unfolding of a lambda under the further guard that its body
doesn't: `(=> bs (=> (not fails) (= lhs rhs)))`. The constant `fails` has its definition where `bs`
holds, `(=> bs (= fails ft))`, so that the application has a value follows from the literals that
`ft` makes known where it is false. Here the rules about unfoldings are checked under the guards
together, with what the constants that are false under them make known (`derivedG`).
-/

namespace Inox.Rules

open Eo SmtEval Smtm Inox.Fresh Inox.Extend Inox.Bridge Inox.Model Inox.Semantics

set_option linter.unusedSectionVars false
set_option linter.concreteInstances false

/-- The literals `K`, with those that the false constants among `N` make known by their definitions
`defs`, reduced under `K`, and so on, `n` times. -/
def closeF (defs : List (SmtTerm × SmtTerm)) : Nat → List (SmtTerm × Bool) → List (SmtTerm × Bool) →
    List (SmtTerm × Bool)
  | 0, K, _ => K
  | n + 1, K, N =>
    let N' := N.flatMap fun p => if p.2 then [] else
      (defs.filter fun d => decide (d.1 = p.1)).flatMap fun d => lits (red K d.2) false
    if N'.isEmpty then K else closeF defs n (K ++ N') N'

/-- The definitions of constants among the clauses `cs` whose guards hold under `g`. -/
def guardedDefs (p : Paths) (cs : List Term) (g : SmtTerm) : List (SmtTerm × SmtTerm) :=
  let K := p.under g
  (cs.map __eo_to_smt).filterMap fun
    | .imp a (.eq x d) => if conjunctsTrueIn K g a then some (x, d) else none
    | _ => none

/-- The guard `g` with the literals that it makes known (`closeF`). -/
def derivedG (p : Paths) (cs : List Term) (g : SmtTerm) : SmtTerm :=
  let K := p.under g
  let defs := p.defs ++ guardedDefs p cs g
  (closeF defs defs.length K K).foldl
    (fun g l => .and g (if l.2 then l.1 else .not l.1)) g

/-- The unfoldings of the applications of the lambdas `qs` under two guards, and the assumptions of
their bodies, given the clauses `cs`. -/
def lamUnfoldD (p : Paths) (cs : List Term) (J : List (SmtTerm × SmtTerm)) (D : List Data)
    (S : List Sig) (qs : List LamCode) : Term → Bool :=
  impB fun prem conc =>
    match asImp conc with
    | some (g, c) =>
      let prem := derivedG p cs (.and prem g)
      (match asEq c with
        | some (lhs, rhs) => qs.any (lamUnfoldAtB p J D S prem lhs rhs)
        | none => false) ||
      qs.any (lamAssumesAtB p J D S prem c)
    | none => false

section Sound
variable [FunTyping]
variable {G : Graph} [G.Reads] {O : Oracle} {P : Program} {D : List Data} {S : List Sig}
  {Γ : List (Id × Ty)} {env : Env} {r : TermSteps} {Rf : List Refinement}

theorem kSound_closeF (hty : LogosTyping) {M : SmtModel} (hw : model_wf M)
    {defs : List (SmtTerm × SmtTerm)}
    (hd : ∀ d ∈ defs, __smtx_model_eval M (.eq d.1 d.2) = SmtValue.Boolean true) :
    ∀ (n : Nat) {K N : List (SmtTerm × Bool)}, KSound M K → KSound M N →
      KSound M (closeF defs n K N)
  | 0, _, _, hK, _ => hK
  | n + 1, K, N, hK, hN => by
    simp only [closeF]
    split
    · exact hK
    · have hN' : KSound M (N.flatMap fun p => if p.2 then [] else
          (defs.filter fun d => decide (d.1 = p.1)).flatMap fun d => lits (red K d.2) false) := by
        intro l hl
        obtain ⟨p, hp, hl⟩ := List.mem_flatMap.mp hl
        split at hl
        · cases hl
        next hp2 =>
        obtain ⟨d, hdm, hl⟩ := List.mem_flatMap.mp hl
        simp only [List.mem_filter, decide_eq_true_eq] at hdm
        have h1 := hN p hp
        rw [Bool.not_eq_true] at hp2
        rw [hp2, ← hdm.2] at h1
        have h2 := hd d hdm.1
        have h4 : __smtx_model_eval M d.2 = SmtValue.Boolean false := by
          simp only [__smtx_model_eval, h1] at h2
          generalize __smtx_model_eval M d.2 = v at h2
          cases v <;> simp_all [__smtx_model_eval_eq, native_veq]
        exact lits_sound _ false (by rw [eval_red hty hw hK, h4]) l hl
      exact kSound_closeF hty hw hd n (kSound_append hK hN') hN'

theorem derivedG_sound (hty : LogosTyping) {p : Paths} {M : SmtModel}
    (hctx : Ctx G O P D S Γ env p M) {cs : List Term}
    (hcs : ∀ c ∈ cs, __smtx_model_eval M (__eo_to_smt c) = SmtValue.Boolean true) {g : SmtTerm}
    (hg : __smtx_model_eval M g = SmtValue.Boolean true) :
    __smtx_model_eval M (derivedG p cs g) = SmtValue.Boolean true := by
  have hK := kSound_under_prem hty hctx hg
  have hd : ∀ d ∈ p.defs ++ guardedDefs p cs g,
      __smtx_model_eval M (.eq d.1 d.2) = SmtValue.Boolean true := by
    intro d hd
    rcases List.mem_append.mp hd with hd | hd
    · exact hctx.defs d hd
    obtain ⟨t, ht, hd⟩ := List.mem_filterMap.mp hd
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp ht
    split at hd
    · next a x e he =>
      split at hd
      · next ha =>
        cases hd
        have h := hcs c hc
        rw [he] at h
        have ha := eval_of_conjunctsTrueIn hty hctx.wf hK hg ha
        simp only [__smtx_model_eval, ha] at h
        simpa only [__smtx_model_eval] using (Inox.imp_true h).resolve_left (by simp)
      · cases hd
    · cases hd
  have key : ∀ (L : List (SmtTerm × Bool)) (g : SmtTerm), KSound M L →
      __smtx_model_eval M g = SmtValue.Boolean true →
      __smtx_model_eval M (L.foldl (fun g l => .and g (if l.2 then l.1 else .not l.1)) g) =
        SmtValue.Boolean true := by
    intro L
    induction L with
    | nil => exact fun _ _ h => h
    | cons l L ih =>
      intro g hL hg
      refine ih _ (fun q hq => hL q (List.mem_cons_of_mem _ hq)) (and_of_true hg ?_)
      have := hL l List.mem_cons_self
      split
      · next h => rwa [h] at this
      · next h => rw [Bool.not_eq_true] at h; rw [h] at this; exact not_of_false this
  exact key _ g (kSound_closeF hty hctx.wf hd _ hK hK) hg

/-- **The unfoldings under two guards hold** in the intended models where the codes of the lambdas have
their meaning, and where the guards of `J` imply that its calls have values. -/
theorem holds_lamUnfoldD (C : RulesCtx G O P D S Γ env r Rf) {T : LamTab}
    {J : List (SmtTerm × SmtTerm)} {K : SmtModel → Prop}
    (vals : ∀ M, Intended G O P D S Γ env r M → K M → Satisfies M (extend r.base r.fresh) →
      Inv G O P D S M J)
    (hT : ∀ M, Intended G O P D S Γ env r M → K M → model_wf M → T.Means G O P D S M) {t : Term}
    (h : (dataCheck D && lamUnfoldD (pathsI r) (extend r.base r.fresh)
      (lamCalls r (pathsI r) D S T.run J) D S T.run t) = true) {assums : List Term}
    (hsub : ∀ a ∈ extend r.base r.fresh ++ r.facts.takeWhile (fun x => !decide (x = t)),
      a ∈ assums) : Holds (fun M => Intended G O P D S Γ env r M ∧ K M) assums t := by
  intro M ⟨hI, hK⟩ hsat
  simp only [Bool.and_eq_true] at h
  have hctx := lamCtx C hsub hI hsat
  have hR := (hT M hI hK hctx.wf).runs
  have hJ := inv_lamCalls C hctx (vals M hI hK (lamSat hsub hsat)) hR
  refine impB_sound C.hty hctx.wf h.2 fun prem conc hp hb hat => ?_
  split at hat
  swap
  · cases hat
  next g c hi =>
  rw [asImp_eq hi] at hb ⊢
  refine eval_imp_of C.hty hctx.wf hb fun hg => ?_
  have hp' := derivedG_sound C.hty hctx (lamSat hsub hsat).2 (and_of_true hp hg)
  simp only [Bool.or_eq_true, List.any_eq_true] at hat
  rcases hat with hat | ⟨q, hq, hat⟩
  · split at hat
    · next lhs rhs hu =>
      obtain ⟨q, hq, hat⟩ := List.any_eq_true.mp hat
      rw [asEq_eq hu]
      exact lamUnfoldAt_sound C h.1 hctx hJ (hR q hq) hp' hat
    · cases hat
  · exact lamAssumesAt_sound C h.1 hctx hJ (hR q hq) hp' hat

end Sound

end Inox.Rules
