/- Copyright 2009-2026 EPFL, Lausanne -/
module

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
  | _, _, _, _, .set h hok, hl => .set (treq_worlds h hl) hok
  | _, _, _, _, .bag (hsd := _) h, hl => .bag (trbq_worlds h hl)
  | _, _, _, _, .map h hd hok, hl => .map (trmq_worlds h hl) (trq_worlds hd hl) hok
  | _, _, _, _, .refine h, hl => .refine (trq_worlds h hl)
  | _, _, _, _, .perm hT ha hb h, _ => .perm hT ha hb h
  | _, _, _, _, .mapS hK h hd hok, hl => .mapS hK (fun κ => trcq_worlds (h κ) hl) (trq_worlds hd hl) hok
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

/-- Type-checked closures of functions with first-order results that have the same results, as a leaf
relation. -/
def resLeaf (Ws : Oracle → Prop) (O : Oracle) (P : Program) : LeafRel where
  rel Ts U b c := TCV O P (.FunctionType Ts U) b ∧ TCV O P (.FunctionType Ts U) c ∧ FoTy P U ∧
    ResTo Ws O P Ts b c ∧ ResTo Ws O P Ts c b
  syn := True

instance : Syn (some (resLeaf Ws O P)) := ⟨fun _ h => by cases h; trivial⟩

theorem trq_resLeaf {V : Oracle → Prop} {T : Ty} {a b : Value}
    (h : TRq V P (some (resLeaf Ws O P)) T a b) : TCV O P T a ∧ TCV O P T b :=
  trq_tcv h ⟨_, rfl, fun _ _ _ _ h => ⟨h.1, h.2.1⟩⟩

theorem trlq_resLeaf {V : Oracle → Prop} {Ts : List Ty} {xs ys : List Value}
    (h : TRLq V P (some (resLeaf Ws O P)) Ts xs ys) : TCVL O P Ts xs ∧ TCVL O P Ts ys :=
  trlq_tcv h ⟨_, rfl, fun _ _ _ _ h => ⟨h.1, h.2.1⟩⟩

section
variable (hW : ∀ W, Ws W → Runs W P) (hA : ∀ W, Ws W → ApplyMono W P)
include hW hA

/-- Closures with the same results give related results at related arguments. -/
theorem resLeaf_ok {V : Oracle → Prop} (hV : ∀ W, V W → Ws W) :
    LeafOk V P (some (resLeaf Ws O P)) := by
  rintro L hL
  cases hL
  refine ⟨trivial, ?_⟩
  rintro Ts U b c ⟨-, hc, hU, hbc, -⟩ xs ys hxy W w n r hr
  have hy := (trlq_resLeaf hxy).2
  obtain ⟨N, r', hr', he⟩ := hbc W (hV W w) ys hy n r hr
  have hrun := hW W (hV W w)
  refine ⟨N, r', fun m hm => hA W (hV W w) _ _ hm _ _ _ hr', fun a ha => ?_⟩
  exact .perm hU (tr_valTy ha)
    (tcv_valTy (tcv_apply (fun _ => tcv_eval hrun.rest hrun.mono _) (tcv_oracle hc) (tcvl_oracle hy) hr'))
    ((tr_fo ha hU).trans he)

/-- Closures related with the leaf relation have the same results. -/
theorem resTo_of_trq {Ts : List Ty} {U : Ty} {f g : Value} (hU : FoTy P U)
    (h : TRq Ws P (some (resLeaf Ws O P)) (.FunctionType Ts U) f g) : ResTo Ws O P Ts f g := by
  intro W w xs hx n r hr
  have hrun := hW W w
  have hok := resLeaf_ok (O := O) hW hA fun _ h => h
  obtain ⟨N, r', hrr, hN⟩ := tr_apply_leaf w
    (fun _ => tr_congr_leaf w hrun.rest hrun.mono hok _) hok h (tcvl_tr hx) r hr
  exact ⟨N, r', hN N (Int.le_refl _), tr_fo hrr hU⟩

theorem resLeaf_symm {V : Oracle → Prop} : LeafSymm V P (some (resLeaf Ws O P)) := by
  intro T a b h
  refine trq_symm_of h fun L hL => ?_
  cases hL
  refine ⟨fun Ts U a b c hab hba ⟨hb, hc, hU, hbc, hcb⟩ => ?_, fun h => absurd trivial h⟩
  have ha := (trq_resLeaf hab).1
  refine .comp (hs := trivial) (.comp (hs := trivial) (tcv_tr hc) ⟨hc, hb, hU, hcb, hbc⟩
    (tcv_closure hc) (tcv_closure hb)) ⟨hb, ha, hU, ?_, ?_⟩ (tcv_closure hc) (tcv_closure ha)
  · exact resTo_of_trq hW hA hU (trq_worlds hba (by simp))
  · exact resTo_of_trq hW hA hU (trq_worlds hab (by simp))

theorem resLeaf_oks : LeafOks Ws P (some (resLeaf Ws O P)) := fun _ _ hV =>
  ⟨resLeaf_ok hW hA hV, resLeaf_symm hW hA⟩

end

/-- **Function values with the same results are of one class**, where the results are of a
first-order type: at all arguments of type-checked closures, with every oracle of `World`. -/
theorem csame_of_same (hO : O.Sound) {P' : Program} (hTW : O.TypingWF P') {Ts : List Ty} {U : Ty}
    (hU : FoTy P U) {f g : Value} (hf : SelfT O P (.FunctionType Ts U) f)
    (hg : SelfT O P (.FunctionType Ts U) g) (h1 : ResTo (World O P) O P Ts f g)
    (h2 : ResTo (World O P) O P Ts g f) : CSame O P (.FunctionType Ts U) f g := by
  have hW : ∀ W, World O P W → Runs W P := fun _ => runs_world hO hTW
  have hA : ∀ W, World O P W → ApplyMono W P := by
    rintro W (rfl | ⟨-, qa, -, rfl⟩)
    · exact fun n m h f vs x hx => (apply_mono_all hO h f vs).ok hx
    · exact applyMono_withAnswers hO qa
  have tf := hf.tcv
  have tg := hg.tcv
  exact .step ⟨hf, hg, .inl (.tr _ (resLeaf_oks (O := O) hW hA)
    (.comp (hs := trivial) (tcv_tr tf) ⟨tf, tg, hU, h1, h2⟩ (tcv_closure tf) (tcv_closure tg))
    (.comp (hs := trivial) (tcv_tr tg) ⟨tg, tf, hU, h2, h1⟩ (tcv_closure tg) (tcv_closure tf)))⟩

end Inox.Joined
