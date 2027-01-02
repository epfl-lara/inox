/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Rules.Coverage.GeneratorEnables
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
# The instances of a template are printed through its views

Inox's instances of a template are its images under a substitution `s`: of its parameters by the arguments of
the call that it unfolds, and of its other symbols by new ones (`Unfold`, `(instance k ((x v) …))`). So the views
through which a template prints its model's rows give those of each instance, composed with `s`, and what
`PrintedInstance.Ok` asks of an instance follows from what it asks of the template, where the substitution
keeps the start a constant and the certificate defines the instance's meanings once.
-/

namespace Inox.Rules.Coverage.Gen

open SmtEval Smtm Inox Inox.Fresh Inox.Bridge

theorem Homo.comp {s w : SmtTerm → SmtTerm} (hs : Homo s) (hw : Homo w) : Homo (s ∘ w) :=
  ⟨fun b => by simp [hw.bool, hs.bool], fun x => by simp [hw.not, hs.not],
    fun x y => by simp [hw.and, hs.and], fun x y => by simp [hw.or, hs.or], fun x y => by simp [hw.imp, hs.imp],
    fun x y => by simp [hw.lt, hs.lt], fun x y => by simp [hw.leq, hs.leq], fun x y => by simp [hw.gt, hs.gt],
    fun x y => by simp [hw.geq, hs.geq], fun c a b => by simp [hw.ite, hs.ite]⟩

namespace Sites

/-- `sts'` has the image under `s` of each `define` step of `sts`. -/
def StepsImage (s : SmtTerm → SmtTerm) (sts sts' : List Extend.Step) : Prop :=
  ∀ B R, Extend.Step.define B R ∈ sts →
    ∃ B' R', Extend.Step.define B' R' ∈ sts' ∧ __eo_to_smt B' = s (__eo_to_smt B) ∧ __eo_to_smt R' = s (__eo_to_smt R)

/-- **The rows of an image of a template are printed through the views composed with the substitution.** -/
theorem PrintedExp.image {w v s : SmtTerm → SmtTerm} {c : Clauses} {sts sts' : List Extend.Step}
    (h : PrintedExp w v c sts) (hi : StepsImage s sts sts') : PrintedExp (s ∘ w) (s ∘ v) c sts' where
  paths x hx := by
    obtain ⟨B, R, hst, hB, hR⟩ := h.paths x hx
    obtain ⟨B', R', hst', hB', hR'⟩ := hi B R hst
    exact ⟨B', R', hst', by rw [hB', hB]; rfl, by rw [hR', hR]; rfl⟩
  exp x hx := by simp only [Function.comp, h.exp x hx]
  means x hx := by
    obtain ⟨B, R, hst, hB, hR⟩ := h.means x hx
    obtain ⟨B', R', hst', hB', hR'⟩ := hi B R hst
    exact ⟨B', R', hst', by rw [hB', hB]; rfl, by rw [hR', hR]; rfl⟩
  mexp x hx := by simp only [Function.comp, h.mexp x hx]

/-- The image of the instance `I` under `s`, with the steps `sts'`. -/
def PrintedInstance.image (I : PrintedInstance) (s : SmtTerm → SmtTerm) (sts' : List Extend.Step) :
    PrintedInstance :=
  { I with w := s ∘ I.w, v := s ∘ I.v, sts := sts' }

/-- **An image of a template that is printed through its views is printed through theirs composed with the
substitution**: where `s` keeps the connectives (`Homo`), takes the start to a constant, and the certificate
defines the meanings of the image once, as the checker reads them (`MeansOk`). -/
theorem PrintedInstance.Ok.image {r : TermSteps} {I : PrintedInstance} (h : I.Ok r) {s : SmtTerm → SmtTerm}
    (hs : Homo s) {sts' : List Extend.Step} (hi : StepsImage s I.sts sts')
    (hstart : ∃ n T, s (I.w I.start) = .UConst n T) (hm : (I.image s sts').MeansOk r) :
    (I.image s sts').Ok r where
  hyp := h.hyp
  tame := h.tame
  printed := h.printed.image hi
  homo := hs.comp h.homo
  vstart := by simp only [PrintedInstance.image, Function.comp, h.vstart]
  start := hstart
  eq := h.eq
  term := h.term
  means := hm
  wv x hx := by simp only [PrintedInstance.image, Function.comp, h.wv x hx]
  fuelOk := h.fuelOk

end Sites

end Inox.Rules.Coverage.Gen
