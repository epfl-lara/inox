/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.TypedEval
public import Inox.QEquiv
public import Inox.EquivSymm
public import Inox.Extensional
public import Inox.MonoWith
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
# What the classes of the codes need of an oracle

Evaluation is monotone in the fuel and gives equivalent results at equivalent values (`Runs`), with
the answers of a sound oracle and with any that agree with determination. Related functions, applied
to related arguments, have related results (`tr_apply_allR`).
-/

namespace Inox.Joined

open Inox.Semantics Inox.Bridge Inox.Classes

variable {O : Oracle} {P : Program}

/-! ## Applications of equivalent values -/

/-- Evaluation reads neither which closures the oracle admits nor its lambdas. -/
noncomputable def withAdmits (O : Oracle) (a : Program → Ty → Value → Bool) : Oracle :=
  { O with admits := a, lambdas := Oracle.base.lambdas }

set_option smartUnfolding false in
theorem apply_withAdmits (a : Program → Ty → Value → Bool) :
    apply (withAdmits O a) = apply O := by
  with_unfolding_all rfl

set_option smartUnfolding false in
theorem call_withAdmits (a : Program → Ty → Value → Bool) :
    call (withAdmits O a) = call O := by
  with_unfolding_all rfl

set_option smartUnfolding false in
theorem keys_cover_withAdmits (a : Program → Ty → Value → Bool) :
    keys_cover (withAdmits O a) = keys_cover O := by
  with_unfolding_all rfl

/-- Equivalent function values give equivalent results at equivalent arguments, with an oracle
that answers equivalent questions alike. -/
theorem apply_ev (hO : O.SoundRest) {P' : Program} (hT : O.TypingWF P') {gd : Bool} {n : Int}
    {f g : Value} {xs ys : List Value} (hf : Inox.Equivalent.EV f g)
    (hx : Inox.Equivalent.EVs xs ys) :
    Inox.Equivalent.RR Inox.Equivalent.EV (apply O P gd n f xs) (apply O P gd n g ys) := by
  have hO' : (withAdmits O Oracle.base.admits).SoundRest :=
    { value_eq := fun P n a b => by rw [call_withAdmits, keys_cover_withAdmits]; exact hO.value_eq P n a b
      values_eq := hO.values_eq, set_contains := hO.set_contains,
      subset := hO.subset, bag_get := hO.bag_get, sub_bag := hO.sub_bag, map_get := hO.map_get,
      same_entries := hO.same_entries, resolve := hO.resolve,
      resolve_params := hO.resolve_params, resolve_all := hO.resolve_all }
  have hR : (withAdmits O Oracle.base.admits).Respects := by
    rw [hO'.eq_base rfl rfl]
    refine Inox.QEquiv.respects_withAnswers Oracle.base_respects fun P env p env2 q hpq => ?_
    exact ⟨hT.respecting (.assumption_holds P env p) (.assumption_holds P env2 q)
        (.inr (.step (.assumption_holds hpq))),
      hT.respecting (.assumption_fails P env p) (.assumption_fails P env2 q)
        (.inr (.step (.assumption_fails hpq)))⟩
  rw [← apply_withAdmits Oracle.base.admits]
  exact (Inox.Equivalent.eqr_iff _ _).1 (Inox.Equivalent.apply_respects hR n hf hx)

/-- Environments that give each variable equivalent values. -/
def LookEV (E1 E2 : List Binding) : Prop :=
  ∀ x, Inox.Semantics.equiv_lookup x E1 x E2 = true

theorem lookEV_cons {E1 E2 : List Binding} (h : LookEV E1 E2) (x : Id) {a b : Value}
    (hab : Inox.Equivalent.EV a b) : LookEV (.Binding x a :: E1) (.Binding x b :: E2) := by
  intro y
  have := h y
  rw [Inox.Equivalent.lookup_eq] at this ⊢
  by_cases hy : y = x
  · subst hy; simpa [lookup_var, Inox.Equivalent.lk] using hab
  · simpa only [lookup_var, hy, dite_false] using this

theorem lookEV_refl (E : List Binding) : LookEV E E := fun x =>
  Inox.Equivalent.lookup_refl E x fun v _ => Inox.Equivalent.eqv_refl v

/-- Such environments are related for every match of an expression with itself. -/
theorem LookEV.rel {E1 E2 : List Binding} (h : LookEV E1 E2) {ps : List IdPair}
    (hd : Inox.Equivalent.Diag ps) : Inox.Equivalent.Rel [] ps E1 E2 := by
  intro x y qs hq hm
  simp only [pair_var, Option.some.injEq] at hq
  subst hq
  cases hd x y (hm _ List.mem_cons_self)
  exact h x

/-- What the classes of `CSame` need of an oracle: that evaluation with it is monotone in the fuel, and
gives equivalent results at equivalent values. A sound oracle is one (`runs_of_sound`), and so is one
of any answers that agree with determination (`runs_withAnswers`), which needn't be sound. -/
structure Runs (O : Oracle) (P : Program) : Prop where
  rest : O.SoundRest
  mono : CallMono O P
  uniq : ∀ {n m : Int} {f : Value} {vs : List Value} {v w : Value},
    apply O P true n f vs = .Ok v → apply O P true m f vs = .Ok w → v = w
  ev : ∀ {n : Int} {f g : Value} {xs ys : List Value}, Inox.Equivalent.EV f g →
    Inox.Equivalent.EVs xs ys →
    Inox.Equivalent.RR Inox.Equivalent.EV (apply O P true n f xs) (apply O P true n g ys)
  eval_ev : ∀ {n : Int} {E1 E2 : List Binding} {e : Expr}, LookEV E1 E2 →
    Inox.Equivalent.RR Inox.Equivalent.EV (eval O P true n (.Env [] E1) e)
      (eval O P true n (.Env [] E2) e)
  /-- what type-checked bodies assume holds alike in related environments -/
  asm : AsmAlike O P

set_option smartUnfolding false in
theorem eval_withAdmits (a : Program → Ty → Value → Bool) :
    eval (withAdmits O a) = eval O := by
  with_unfolding_all rfl

/-- An oracle of answers that are alike on equivalent questions evaluates as one that answers
alike on equivalent values. -/
theorem respects_answers (hO : O.SoundRest) {qa : Question → Bool}
    (hqa : Respecting QEquiv.SQ qa) :
    ((withAdmits O Oracle.base.admits).withAnswers qa).Respects := by
  have hO' : (withAdmits O Oracle.base.admits).SoundRest :=
    { value_eq := fun P n a b => by rw [call_withAdmits, keys_cover_withAdmits]; exact hO.value_eq P n a b
      values_eq := hO.values_eq, set_contains := hO.set_contains,
      subset := hO.subset, bag_get := hO.bag_get, sub_bag := hO.sub_bag, map_get := hO.map_get,
      same_entries := hO.same_entries, resolve := hO.resolve,
      resolve_params := hO.resolve_params, resolve_all := hO.resolve_all }
  rw [show (withAdmits O Oracle.base.admits).withAnswers qa = Oracle.base.withAnswers qa by
    rw [hO'.eq_base rfl rfl]; rfl]
  exact Inox.QEquiv.respects_withAnswers Oracle.base_respects fun P env p env2 q hpq =>
    ⟨hqa (.assumption_holds P env p) (.assumption_holds P env2 q)
        (.inr (.step (.assumption_holds hpq))),
      hqa (.assumption_fails P env p) (.assumption_fails P env2 q)
        (.inr (.step (.assumption_fails hpq)))⟩

/-- The oracle of answers that agree with determination by class. -/
theorem runs_withAnswers [KeepsAdmitted O P] (hO : O.Sound) {qa : Question → Bool} (hqa : O.ConsistentC qa) :
    Runs (O.withAnswers qa) P where
  asm := AsmsAlike.asms hqa
  rest := O.soundRest_withAnswers hO.toSoundRest qa
  mono := fun g _ _ hnm f tps tenv vs => by
    rw [← Inox.QEquiv.call_with_eq]
    exact Inox.BridgeWith.call_mono_all hO hnm f tps tenv vs
  uniq := fun h h' => by
    rw [← Inox.QEquiv.apply_with_eq] at h h'
    exact Inox.BridgeWith.apply_ok_unique hO h h'
  ev := fun {n f g xs ys} hf hx => by
    rw [show apply (O.withAnswers qa) = apply ((withAdmits O Oracle.base.admits).withAnswers qa)
      from (apply_withAdmits (O := O.withAnswers qa) Oracle.base.admits).symm]
    exact (Inox.Equivalent.eqr_iff _ _).1
      (Inox.Equivalent.apply_respects (respects_answers hO.toSoundRest hqa.1) n hf hx)
  eval_ev := fun {n E1 E2 e} h => by
    rw [show eval (O.withAnswers qa) = eval ((withAdmits O Oracle.base.admits).withAnswers qa)
      from (eval_withAdmits (O := O.withAnswers qa) Oracle.base.admits).symm]
    obtain ⟨ps, hp, hd⟩ := Inox.Equivalent.refl_expr (Inox.Equivalent.TEq.self [])
      Inox.Equivalent.Diag.nil e
    exact (Inox.Equivalent.eqr_iff _ _).1 (Inox.Equivalent.eval_respects
      (respects_answers hO.toSoundRest hqa.1) n [] [] hp (h.rel hd))

/-- `Runs` of an oracle `W` that admits no more than `O`. -/
structure RunsAt (O W : Oracle) (P : Program) : Prop extends Runs W P where
  adm : AskOf (.admitted O P) W P

theorem runsAt_withAnswers [KeepsAdmitted O P] (hO : O.Sound) {qa : Question → Bool} (hqa : O.ConsistentC qa) :
    RunsAt O (O.withAnswers qa) P := ⟨runs_withAnswers hO hqa, askOf_withAnswers.2 rfl⟩

theorem runs_of_sound [KeepsAdmitted O P] (hO : O.Sound) {P' : Program} (hTW : O.TypingWF P') : Runs O P := by
  have := runs_withAnswers (P := P) hO hTW.consistentC
  exact this

/-- Applications eventually related, with the oracle's fuel lemmas: `tr_apply_leaf` at every fuel. -/
theorem tr_apply_allR {Ws : Oracle → Prop} (hW : Ws O) (hO : Runs O P) {L : LeafRel}
    [ht : Takes A P (some L)] [hs : LeafSym P L] (hl : LeafOk Ws P (some L))
    (hq : AskOf A O P) {Ts : List Ty} {U : Ty} {f g : Value}
    (hfg : TRq Ws P (some L) (.FunctionType Ts U) f g) {xs ys : List Value} (hxy : TRLq Ws P (some L) Ts xs ys)
    (hx : List.Forall₂ (leafAsks (some L)) Ts xs) (hy : List.Forall₂ (leafAsks (some L)) Ts ys) {n : Int}
    {a : Value} (ha : apply O P true n f xs = .Ok a) :
    ∃ m b, apply O P true m g ys = .Ok b ∧ TRq Ws P (some L) U a b := by
  obtain ⟨N, b, hab, hN⟩ :=
    tr_apply_leaf (n := n) hW (fun _ => id) (fun _ => tr_congr_leaf hW hO.rest hO.mono hl (hO.asm ht hs hW hl hq) (n - 1)) hl hfg hxy hx hy a ha
  exact ⟨N, b, hN N (Int.le_refl _), hab⟩

end Inox.Joined
