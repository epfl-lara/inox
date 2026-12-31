/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Quotient.Invariants
public import Inox.Rules.FRespectsGraph
import all Inox.Semantics

@[expose] public section


/-!
# Function values that are equivalent to ones that obey the discipline

`exists_exact` finds an oracle that admits exactly the closures that obey its discipline, where the
rules of the program give equivalent code the same types. The laws of templates, such as those of
the operations on reals, don't: a template may read one variable twice, and equivalent code may
have two variables there, with values that are equivalent and not the same.

Here the discipline is asked of a member of the class of each closure (`ClassDisciplined`). The
closures that are equivalent to such a closure are too, whatever the rules, so some oracle admits
exactly these (`exists_exact_classes`), for programs with templates too. It is enough for the
assumption of the solver, because evaluation doesn't tell equivalent code apart
(`assumption_of_check_classes`, with `Coded`).
-/

namespace Inox.Quotient
open Inox.Semantics Inox.Bridge Inox.FMono

/-- The value of the function type `T` is of the class of one that obeys the discipline. -/
def ClassDisciplined (E : Bool → Id → Bool) (D : Rules) (O : Oracle) (P : Program)
    (Rep : Id → List Ty → Value → Prop) (Te : List TypeBinding → List TypeBinding → Prop) (T : Ty)
    (v : Value) : Prop := ∃ w, Classes.Same v w ∧ Disciplined E D O P Rep Te T w

section
variable {E : Bool → Id → Bool} {D : Rules} {O : Oracle} {P : Program}
  {Rep : Id → List Ty → Value → Prop} {Te : List TypeBinding → List TypeBinding → Prop}

/-- An oracle that only admits closures of the classes of those that obey the discipline has it, but
for those of literals, which obey it. -/
theorem classDiscipline_of_admits {W : Prop} (hW : W) (hr : ∀ tys, Te tys tys)
    (h : HasQuotients P → ∀ T v, O.admits P T v = true → ClassDisciplined E D O P Rep Te T v) :
    ClassDiscipline E W D O P Rep Te := by
  intro hQ T v ts u hT hv _
  cases v <;> simp only [admitted, Bool.and_false, Bool.false_eq_true, Bool.and_eq_true,
    Bool.or_eq_true] at hv
  rcases hv.2 with hb | hb
  · exact .of (discipline_inert hr hT hv.1 hb)
  · obtain ⟨w, hs, hd⟩ := h hQ _ _ hb
    exact ⟨w, hs, .inr hW, (disciplined_iff (by rw [← hT, erase_erase])).1 (hT ▸ hd)⟩

/-- Evaluation doesn't tell equivalent code apart, for an oracle whose extensional equality
doesn't. -/
theorem coded_of {PW : Program} (hO : O.Sound) (hR : O.Respects) (hT : O.TypingWF PW)
    (hE : FEquivalent.ExtRespects O P) (hs : RespRep P Rep) : Coded O P Rep where
  code :=
    { sound := hO, oracle := hR, graph := Rules.graphRespects_noGraph, ext := hE
      types := fun vs h => QEquiv.qe_eq hT.respecting
        (.params_have_types (Equivalent.values_refl' vs) (Rules.forall_true_env_raw h)) }
  ans := hT.respecting
  rep := hs

end

/-- Where the representations don't hang on the closures that the oracle admits, some oracle admits
exactly the closures of the classes of those that obey its discipline, if for one oracle the laws of
the equivalences hold, and the invariants of the sorts have the same results whatever is assumed of
propositions, on the values of the classes of those that programs compute or compare. -/
theorem exists_exact_classes {E : Bool → Id → Bool} {P : Program} {dc : Decls}
    {Rep : Id → List Ty → Value → Prop} (hs : RespRep P Rep)
    {a₀ : Program → Ty → Value → Bool} (h₀ : Admission P a₀) (hL : Laws (admitting a₀) P Rep)
    (hI : InvClasses (dc.rules P (admitting a₀)) (admitting a₀) P Rep (SameTys (admitting a₀))) :
    ∃ a, Admission P a ∧ Laws (admitting a) P Rep ∧ ∀ T v, (admitting a).admits P T v = true ↔
      ClassDisciplined E (dc.rules P (admitting a)) (admitting a) P Rep (SameTys (admitting a))
        T v := by
  classical
  let a : Program → Ty → Value → Bool := fun P' T v => decide (P' = P →
    ClassDisciplined E (dc.rules P (admitting a₀)) (admitting a₀) P Rep (SameTys (admitting a₀)) T v)
  have ha : Admission P a :=
    { closed := fun P' T v w h => decide_eq_decide.2
        ⟨fun H e => let ⟨u, h1, h2⟩ := H e; ⟨u, .trans (.step (Equivalent.eqv_symm h)) h1, h2⟩,
          fun H e => let ⟨u, h1, h2⟩ := H e; ⟨u, .trans (.step h) h1, h2⟩⟩
      other := fun T v => by simp [a, otherProgram_ne] }
  have hs' := admitting_same a₀ a
  refine ⟨a, ha, laws_same hs' hL, fun T v => ?_⟩
  have e := related_same_classes (dc := dc) h₀.typingWF h₀.sound ha.typingWF ha.sound hs' hL hs hI
  rw [admitting_admits, ← rules_same hs'.toSameRest, ← sameTys_same hs'.toSameRest]
  have e' : ClassDisciplined E (dc.rules P (admitting a₀)) (admitting a₀) P Rep
      (SameTys (admitting a₀)) T v = ClassDisciplined E (dc.rules P (admitting a₀)) (admitting a) P
        Rep (SameTys (admitting a₀)) T v := by
    unfold ClassDisciplined Disciplined
    rw [e]
  rw [← e']
  exact decide_eq_true_iff.trans ⟨fun H => H rfl, fun H _ => H⟩

/-- `exists_exact_classes` where the invariants pass the check. -/
theorem exists_exact_classes_checked {E : Bool → Id → Bool} {P : Program} {dc : Decls}
    {I : InvDecls} (hI : checkInvs P dc I = true) {Rep : Id → List Ty → Value → Prop}
    (hs : RespRep P Rep)
    (hR : ((sorts P).all fun | .Sort s _ _ _ => invOf P I.fo s) = true ∨ ∀ f θ x, Rep f θ x → NoFn x)
    {a₀ : Program → Ty → Value → Bool} (h₀ : Admission P a₀) (hL : Laws (admitting a₀) P Rep) :
    ∃ a, Admission P a ∧ Laws (admitting a) P Rep ∧ ∀ T v, (admitting a).admits P T v = true ↔
      ClassDisciplined E (dc.rules P (admitting a)) (admitting a) P Rep (SameTys (admitting a))
        T v :=
  exists_exact_classes hs h₀ hL (checkInvs_classes hI h₀.sound.toSoundRest hR)

end Inox.Quotient
