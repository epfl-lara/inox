/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Rules.Coverage.GeneratorReruns

@[expose] public section

/-!
# The merged arguments rerun the calls of the branches, without a premise on the reruns

GeneratorReach shows that each call the generator's clauses print is at a merged site (`bodySites_msite`) for
any property `A` of the merged arguments that the generator keeps (`ArgPred`), given the rerun of the merged
arguments with `A` (`ArgRun`). Here `A` is `LF`: the let forms of the term have no calls, and the values of its
lets are `Bare`. The no-lets lemmas give `ArgPred o (LF o)`, and GeneratorReruns gives the rerun
(`CallHyp.argRun`, with `rec_bare` for its constants), so the merged sites need no premise on the reruns.
-/

namespace Inox.Rules.Coverage.Gen

open SmtEval Smtm Inox.Fresh Sites

section
variable {o : Ops} (hO : CallHyp o)
include hO

/-- The sources of the runs of `rec` whose results and clauses have lets free of calls: terms with lets free of
calls, and tame terms whose fresh symbols are below the next one. -/
def LFSrc (o : Ops) (N : Nat) (e : SmtTerm) : Prop := LF o e ∨ (TameS o false e ∧ FreshBelow o N e)

/-- The generator's constant results from `Bare` terms are headless: they are `Bare` (`rec_bare`). -/
theorem CallHyp.constHeadless : ConstHeadless o := by
  intro n p fs v pol st s T hv hr
  have h := rec_bare hO.toHyp hO.guardLets hO.fnShaped n p fs v pol st hv
  rw [hr] at h
  exact Classical.not_not.mp h.not

/-- Lets free of calls, with `Bare` values, are kept by the generator: they are a property of the merged
arguments. -/
theorem CallHyp.argPred_lf (hRp : LetsTame.ReplHyp o) : ArgPred o (LF o) (LFSrc o) where
  arg _ _ h ha := LF.arg h ha
  repl a t n pfx T ha h := hO.lf_replaceT ha (hO.freshLeaf n pfx T) (bare_fresh hO.toHyp n pfx T) h
  shaped t h := hO.fnShaped t h
  eq _ _ ha hb := lf_eq ha hb
  fresh n pfx T := lf_of_uconst (hO.freshLeaf n pfx T)
  adds n p fs e pol s he := by
    rcases he with he | ⟨ht, hfr⟩
    · obtain ⟨h1, -, h3⟩ := rec_adds_letsCallFree hO.toHyp hO.guardLets hO.fnShaped n p fs e pol
        (badLet_iff.mp he).1 (badLet_iff.mp he).2 s
      exact ⟨fun x hx hh => h3 x hx hh, badLet_iff.mpr h1⟩
    · obtain ⟨h1, -, h3⟩ := rec_adds_tame hO.toHyp hO.guardLets hO.fnShaped hRp n p fs e pol ht s hfr
      exact ⟨fun x hx hh => h3 x hx hh, badLet_iff.mpr h1⟩
  src _ _ h := .inl h
  srcMono _ _ _ hN h := h.imp id fun h => ⟨h.1, h.2.mono hN⟩
  tame _ _ h hfr := .inr ⟨h, hfr⟩
  letFree _ _ h := .inl (h.weaken fun u hu => by
    rcases hu with ⟨hl, -⟩ | ⟨x, v, hv, -⟩
    · exact .inr hl
    · exact .inl (by simp [hv]))
  free _ h hl := badLet_of_noCall h hl
  leaf f hfa hfb := freeX_of_args iteMarks_badLet (fun _ _ _ h => by subst h; simp [argsOf] at hfa) hfb (by simp [hfa])
  app _ _ hf hx := freeX_apply iteMarks_badLet hf hx
  reruns n := hO.runHyp hO.constHeadless n

/-- The rerun of the merged arguments with lets free of calls, at every fuel. -/
theorem CallHyp.argRun_lf (n : Nat) : ArgRun o (LF o) (fun q a => Gen.rec o n q [] a none) := by
  intro q b1 ta ea s hb hta hea
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hO.argRun hO.constHeadless n q b1 ta ea s hb hta hea
  exact ⟨h1, h2, h3, h4, h5, h6, ((guards_levels o n).1 q [] (ifC b1 ta ea) none s).1⟩

/-- `ArgRunHyp`, with lets free of calls as the property of the merged arguments. -/
theorem CallHyp.argRunHyp (hRp : LetsTame.ReplHyp o) : ArgRunHyp o := ⟨LF o, LFSrc o, hO.argPred_lf hRp, hO.argRun_lf⟩

/-- **Each call the generator's clauses print is at a merged site**, for a source without calls whose let
values are `Bare`, or a tame one. -/
theorem CallHyp.bodySites_msite (hRp : LetsTame.ReplHyp o) {start e₀ : SmtTerm}
    (he : (NoCall o e₀ ∧ LetsOk o e₀) ∨ (TameS o false e₀ ∧ Sites.Deep e₀)) (next : Nat) (hfr : FreshBelow o next e₀) :
    ∀ q ∈ bodySites o start ((Gen.rec o (genFuel e₀) start [] e₀ none).run { next }).1
        ((Gen.rec o (genFuel e₀) start [] e₀ none).run { next }).2.clauses,
      MSite o start e₀ ((Gen.rec o (genFuel e₀) start [] e₀ none).run { next }).2.clauses q.1 q.2 :=
  Sites.bodySites_msite hO.toHyp (hO.argPred_lf hRp) hO.argRun_lf hRp he next hfr

/-- The blockers that the paths of a body define are fresh. -/
theorem CallHyp.bodyRows_blk (hRp : LetsTame.ReplHyp o) {start e₀ : SmtTerm}
    (he : (NoCall o e₀ ∧ LetsOk o e₀) ∨ (Tame o e₀ ∧ Sites.Deep e₀)) (next : Nat) (hfr : FreshBelow o next e₀) : ∀ q ∈ ((Gen.rec o (genFuel e₀) start [] e₀ none).run { next }).2.clauses.paths, Blk o q.1 :=
  Sites.bodyRows_blk hO.toHyp (hO.argPred_lf hRp) hO.argRun_lf hRp he next hfr

end

end Inox.Rules.Coverage.Gen
