/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.TypedClosures
public import Inox.Joined.GTMono
import all Inox.Semantics

@[expose] public section


/-!
# Values of type-checked closures in programs that differ in their interpretations

Two programs with the same functions, constructors, sorts, equality and totality, which differ
only in the interpretations of their uninterpreted functions, have the same values of type-checked
closures (`TCVA`), where their instances that type check are the same (`GTOk`) and they ask the
same of the parts of values. `GTOk` reads the interpretations, as the instances of uninterpreted
functions type check the bodies of their interpretations.
-/

namespace Inox.Joined

open Inox.Semantics

section
variable {fs : List FunDef} {cs : List Constructor} {ss : List ADTSort} {is is' : List Interpretation}
  {eq : FunctionEquality} {ft : FunctionTypes} {A A' : Ask}
  (hGT : ∀ GT, GTOk (.Program fs cs ss is eq ft) GT →
    ∃ GT', InstAgree GT GT' ∧ GTOk (.Program fs cs ss is' eq ft) GT')
  (hA : ∀ T v, A T v → A' T v)
include hGT hA

omit hA in
theorem eqEv_interps {s : Id} {tps Fs : List Ty} (h : EqEv (.Program fs cs ss is eq ft) s tps Fs) :
    EqEv (.Program fs cs ss is' eq ft) s tps Fs :=
  ⟨h.1, let ⟨GT, hg, he⟩ := h.2; let ⟨GT', ha, hg'⟩ := hGT GT hg; ⟨GT', hg', eqOk_mono ha he⟩⟩

set_option linter.unusedSectionVars false

mutual
/-- Values of type-checked closures of a program are such values of a program that differs only
in its interpretations, with the same instances that type check, and that asks less. -/
theorem tcva_interps :
    ∀ {T : Ty} {v : Value}, TCVA A (.Program fs cs ss is eq ft) T v →
      TCVA A' (.Program fs cs ss is' eq ft) T v
  | _, _, .base h => .base h
  | _, _, .tuple h => .tuple (tcvla_interps h)
  | _, _, .adt (hA := h1) hF h heq hta =>
    .adt (hA := ⟨hA _ _ h1.out⟩) hF (tcvla_interps h) (fun e => eqEv_interps hGT (heq e)) hta
  | _, _, .prop Γ hfv hbd hval => .prop Γ hfv hbd fun x T a hx ha => tcva_interps (hval x T a hx ha)
  | _, _, .set (hA := h1) h hok => .set (hA := ⟨hA _ _ h1.out⟩) (tcvea_interps h) hok
  | _, _, .bag (hA := h1) h ht => .bag (hA := ⟨hA _ _ h1.out⟩) (tcvba_interps h) ht
  | _, _, .map (hA := h1) h hd hok =>
    .map (hA := ⟨hA _ _ h1.out⟩) (tcvma_interps h) (tcva_interps hd) hok
  | _, _, .refine h => .refine (tcva_interps h)
  | _, _, .clo (hA := _) GT hG σ Γ hb' hbd hval hag =>
    let ⟨_, hag', hG'⟩ := hGT GT hG
    .clo (hA := ⟨(‹Asked (CloAsk A _ _ _)›).out.imp (hA _ _) (hA _ _)⟩) _ hG' σ Γ (tcE_mono hag' _ _ _ hb') hbd
      (fun x T a hx ha => tcva_interps (hval x T a hx ha)) hag
theorem tcvla_interps :
    ∀ {Ts : List Ty} {xs : List Value}, TCVLA A (.Program fs cs ss is eq ft) Ts xs →
      TCVLA A' (.Program fs cs ss is' eq ft) Ts xs
  | _, _, .nil => .nil
  | _, _, .cons h t => .cons (tcva_interps h) (tcvla_interps t)
theorem tcvea_interps :
    ∀ {T : Ty} {xs : List Value}, TCVEA A (.Program fs cs ss is eq ft) T xs →
      TCVEA A' (.Program fs cs ss is' eq ft) T xs
  | _, _, .nil => .nil
  | _, _, .cons h t => .cons (tcva_interps h) (tcvea_interps t)
theorem tcvba_interps :
    ∀ {T : Ty} {xs : List BagEntry}, TCVBA A (.Program fs cs ss is eq ft) T xs →
      TCVBA A' (.Program fs cs ss is' eq ft) T xs
  | _, _, .nil => .nil
  | _, _, .cons h t => .cons (tcva_interps h) (tcvba_interps t)
theorem tcvma_interps :
    ∀ {K V : Ty} {xs : List MapEntry}, TCVMA A (.Program fs cs ss is eq ft) K V xs →
      TCVMA A' (.Program fs cs ss is' eq ft) K V xs
  | _, _, _, .nil => .nil
  | _, _, _, .cons h hv t => .cons (tcva_interps h) (tcva_interps hv) (tcvma_interps t)
end

end

end Inox.Joined
