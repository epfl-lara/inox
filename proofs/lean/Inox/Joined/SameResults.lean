/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.CollDistinct
public import Inox.Joined.ClassClo
public import Inox.Joined.ExtTy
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
# Function values with the same results

Function values of a type of functions whose results hold no function values are of one class where
they have the same results at every argument of their types, with every oracle of `World`
(`csame_of_same`). The program needn't compare functions: with the same results as the leaf relation of
the typed relation (`resLeaf`), either may stand for the other in every evaluation.
-/

namespace Inox.Joined

set_option linter.unusedSectionVars false
open Inox.Semantics Inox.Bridge

variable [Inox.Bridge.FunTyping] [ByResults]
variable {O : Oracle} {P : Program} {Ws : Oracle → Prop}

mutual
/-- With a leaf relation, the typed relation doesn't depend on the oracles: only the case without one,
of closures related by their values, reads them. -/
theorem trq_worlds {Vs Ws : Oracle → Prop} : ∀ {l : Leaf} {T : Ty} {a b : Value},
    TRq Ws P l T a b → l ≠ none → TRq Vs P l T a b
  | _, _, _, _, .base h, _ => .base h
  | _, _, _, _, .tuple h, hl => .tuple (trlq_worlds h hl)
  | _, _, _, _, .adt hF h heq hta, hl => .adt hF (trlq_worlds h hl) heq hta
  | _, _, _, _, .fo .., hl => absurd rfl hl
  | _, _, _, _, .comp (hs := hy) h hL ha hc, hl => .comp (hs := hy) (trq_worlds h hl) hL ha hc
  | _, _, _, _, .sem (hs := hy) h ha hc, _ => .sem (hs := hy) h ha hc
  | _, _, _, _, .prop (hsd := _) Γ hfv hdom hval hstk, hl =>
    .prop Γ hfv hdom (fun x T a a' h1 h2 h3 => trq_worlds (hval x T a a' h1 h2 h3) hl) hstk
  | _, _, _, _, .any (hs := hy), _ => .any (hs := hy)
  | _, _, _, _, .set h hok, hl => .set (treq_worlds h hl) hok
  | _, _, _, _, .bag (hsd := _) h, hl => .bag (trbq_worlds h hl)
  | _, _, _, _, .map h hd hok, hl => .map (trmq_worlds h hl) (trq_worlds hd hl) hok
  | _, _, _, _, .refine h, hl => .refine (trq_worlds h hl)
  | _, _, _, _, .perm hT hKc ha hb h, _ => .perm hT hKc ha hb h
  | _, _, _, _, .permK hT hKc ha hb h, _ => .permK hT hKc ha hb h
  | _, _, _, _, .mapS hK hKc hcov h hd hok, hl => .mapS hK hKc hcov (fun κ => trcq_worlds (h κ) hl) (trq_worlds hd hl) hok
  | _, _, _, _, .setS hT hx hy h hm hok, hl => .setS hT hx hy (treq_worlds h hl) hm hok
  | _, _, _, _, .clo (hsd := _) GT hGT σ Γ hb hdom hval hstk hag, hl =>
    .clo GT hGT σ Γ hb hdom (fun x T a a' h1 h2 h3 => trq_worlds (hval x T a a' h1 h2 h3) hl) hstk hag

theorem trlq_worlds {Vs Ws : Oracle → Prop} : ∀ {l : Leaf} {Ts : List Ty}
    {xs ys : List Value}, TRLq Ws P l Ts xs ys → l ≠ none → TRLq Vs P l Ts xs ys
  | _, _, _, _, .nil, _ => .nil
  | _, _, _, _, .cons h t, hl => .cons (trq_worlds h hl) (trlq_worlds t hl)

theorem treq_worlds {Vs Ws : Oracle → Prop} : ∀ {l : Leaf} {T : Ty}
    {xs ys : List Value}, TREq Ws P l T xs ys → l ≠ none → TREq Vs P l T xs ys
  | _, _, _, _, .nil, _ => .nil
  | _, _, _, _, .cons h t, hl => .cons (trq_worlds h hl) (treq_worlds t hl)

theorem trbq_worlds {Vs Ws : Oracle → Prop} : ∀ {l : Leaf} {T : Ty}
    {xs ys : List BagEntry}, TRBq Ws P l T xs ys → l ≠ none → TRBq Vs P l T xs ys
  | _, _, _, _, .nil, _ => .nil
  | _, _, _, _, .cons h t, hl => .cons (trq_worlds h hl) (trbq_worlds t hl)

theorem trmq_worlds {Vs Ws : Oracle → Prop} : ∀ {l : Leaf} {K V : Ty}
    {xs ys : List MapEntry}, TRMq Ws P l K V xs ys → l ≠ none → TRMq Vs P l K V xs ys
  | _, _, _, _, _, .nil, _ => .nil
  | _, _, _, _, _, .cons h hv t, hl => .cons (trq_worlds h hl) (trq_worlds hv hl) (trmq_worlds t hl)

theorem trcq_worlds {Vs Ws : Oracle → Prop} : ∀ {l : Leaf} {K V : Ty}
    {d d' : Value} {xs ys : List MapEntry}, TRCq Ws P l K V d d' xs ys → l ≠ none → TRCq Vs P l K V d d' xs ys
  | _, _, _, _, _, _, _, .same h, hl => .same (trmq_worlds h hl)
  | _, _, _, _, _, _, _, .left hV hk h, hl => .left hV hk (trq_worlds h hl)
  | _, _, _, _, _, _, _, .right hV hk h, hl => .right hV hk (trq_worlds h hl)
end

/-- Wherever the application of `b` to arguments of the types `Ts` has a value, that of `c` has one of
the same normal form, with every oracle of `Ws`. -/
def ResTo (Ws : Oracle → Prop) (O : Oracle) (P : Program) (Ts : List Ty) (b c : Value) : Prop :=
  ∀ W, Ws W → ∀ xs, TCVL O P Ts xs → ∀ n r, apply W P true n b xs = .Ok r →
    ∃ m r', apply W P true m c xs = .Ok r' ∧ canonD r = canonD r'

/-- Type-checked closures of functions with first-order results (`FoKeys`) that have the same results, as a leaf
relation. -/
def resLeaf (Ws : Oracle → Prop) (O : Oracle) (P : Program) : LeafRel :=
  askLeaf (.admitted O P) P fun Ts U b c =>
    TCV O P (.FunctionType Ts U) b ∧ TCV O P (.FunctionType Ts U) c ∧ (FoTy P U ∧ FoKeys P U) ∧
      ResTo Ws O P Ts b c ∧ ResTo Ws O P Ts c b

instance [KeepsAdmitted O P] : Takes (.admitted O P) P (some (resLeaf Ws O P)) :=
  inferInstanceAs (Takes _ P (some (askLeaf (.admitted O P) P _)))

instance : LeafSym P (resLeaf Ws O P) := ⟨fun ⟨hb, hc, hU, h1, h2⟩ => ⟨hc, hb, hU, h2, h1⟩, fun h => h.1.weak⟩

section
variable [KeepsAdmitted O P] (hO : O.Sound) (hW : ∀ W, Ws W → RunsAt O W P)
  (hA : ∀ W, Ws W → ApplyMono W P)
include hO hW hA

/-- Closures with the same results give related results at related arguments. -/
theorem resLeaf_ok {V : Oracle → Prop} (hV : ∀ W, V W → Ws W) :
    LeafOk V P (some (resLeaf Ws O P)) := by
  rintro L hL
  cases hL
  refine ⟨trivial, askLeaf_keeps fun W w =>
    ⟨(hW W (hV W w)).rest, (hW W (hV W w)).mono, collsOk_admitted hO (hW W (hV W w)).rest⟩, ?_⟩
  rintro Ts U b c ⟨-, hc, hU, hbc, -⟩ xs ys hxy hy W w n r hr
  have hy := leafAsksL_ask.1 hy
  obtain ⟨N, r', hr', he⟩ := hbc W (hV W w) ys hy n r hr
  have hrun := hW W (hV W w)
  refine ⟨N, r', fun m hm => hA W (hV W w) _ _ hm _ _ _ hr', fun a ha => ?_⟩
  have := collsOk_admitted (P := P) hO hrun.rest
  exact .perm hU.1 hU.2 (tr_valTy ha)
    (tcv_valTy (tcva_apply (fun _ => tcva_eval_at hrun.rest hrun.mono _) hc hy hr'))
    ((tr_fo ha hU.1 hU.2).trans he)

/-- Closures related with the leaf relation have the same results. -/
theorem resTo_of_trq {Ts : List Ty} {U : Ty} {f g : Value} (hU : FoTy P U) (hUk : FoKeys P U)
    (h : TRq Ws P (some (resLeaf Ws O P)) (.FunctionType Ts U) f g) : ResTo Ws O P Ts f g := by
  intro W w xs hx n r hr
  have hrun := hW W w
  have hok := resLeaf_ok (O := O) hO hW hA fun _ h => h
  obtain ⟨N, r', hr', hrr⟩ := tr_apply_allR (A := .admitted O P) w hrun.toRuns hok hrun.adm h (tcvl_tr hx)
    (leafAsksL_ask.2 hx) (leafAsksL_ask.2 hx) hr
  exact ⟨N, r', hr', tr_fo hrr hU hUk⟩

theorem resLeaf_symm {V : Oracle → Prop} : LeafSymm V P (some (resLeaf Ws O P)) := by
  intro T a b h
  refine trq_symm_of h fun L hL => ?_
  cases hL
  refine ⟨fun Ts U a b c hab hba ⟨hb, hc, hU, hbc, hcb⟩ => ?_, fun h => absurd trivial h⟩
  have ha := (trq_fn_asks (fun h => ⟨h.1, h.2.1⟩) hab rfl rfl).1
  refine .comp (hs := trivial) (.comp (hs := trivial) (tcv_tr hc) ⟨hc, hb, hU, hcb, hbc⟩
    (tcv_closure hc) (tcv_closure hb)) ⟨hb, ha, hU, ?_, ?_⟩ (tcv_closure hc) (tcv_closure ha)
  · exact resTo_of_trq hO hW hA hU.1 hU.2 (trq_worlds hba (by simp))
  · exact resTo_of_trq hO hW hA hU.1 hU.2 (trq_worlds hab (by simp))

theorem resLeaf_oks : LeafOks Ws (.admitted O P) P (some (resLeaf Ws O P)) :=
  ⟨⟨_, rfl⟩, fun _ => inferInstance, fun _ h => by cases h; infer_instance, fun _ _ hV _ => ⟨resLeaf_ok hO hW hA hV, resLeaf_symm hO hW hA⟩⟩

end

/-- **Function values with the same results are of one class**, where the results are of a
first-order type whose maps have keys of infinite types: at all arguments of type-checked closures, with every oracle of `World`. -/
theorem csame_of_same [KeepsAdmitted O P] (hO : O.Sound) {P' : Program} (hTW : O.TypingWF P') {Ts : List Ty} {U : Ty}
    (hU : FoTy P U) (hKc : FoKeys P U) {f g : Value} (hf : SelfT O P (.FunctionType Ts U) f)
    (hg : SelfT O P (.FunctionType Ts U) g) (h1 : ResTo (World O P) O P Ts f g)
    (h2 : ResTo (World O P) O P Ts g f) : CSame O P (.FunctionType Ts U) f g := by
  have hW : ∀ W, World O P W → RunsAt O W P := fun _ => runs_world hO hTW
  have hA : ∀ W, World O P W → ApplyMono W P := by
    rintro W (rfl | ⟨-, qa, -, rfl⟩)
    · exact fun n m h f vs x hx => (apply_mono_all hO h f vs).ok hx
    · exact applyMono_withAnswers hO qa
  have tf := hf.tcv
  have tg := hg.tcv
  exact .step ⟨hf, hg, .inl (.tr _ (resLeaf_oks (O := O) hO hW hA)
    (.comp (hs := trivial) (tcv_tr tf) ⟨tf, tg, ⟨hU, hKc⟩, h1, h2⟩ (tcv_closure tf) (tcv_closure tg))
    (.comp (hs := trivial) (tcv_tr tg) ⟨tg, tf, ⟨hU, hKc⟩, h2, h1⟩ (tcv_closure tg) (tcv_closure tf)))⟩

end Inox.Joined
