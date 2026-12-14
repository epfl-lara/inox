/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Rules.Enables

/-!
# The equality rules, under the laws of the equalities

`Reflexivity`, `Symmetry` and `Transitivity` are about the equality function of a type, which
the program defines and which nothing makes an equivalence relation. Their clauses hold in the
models where the calls agree under a stated condition, `EqLaws`: each equality function of `eqs`
has two parameters of one type and is, on the values of that type, reflexive, symmetric and
transitive. The laws are stated up to the translation of values, since two values that the
translation identifies are the same value in the model.

The lemmas need the arguments of the equalities to be values of their type, which is what a call
that gives a value has (`Called`). The blocker of a `Symmetry` rule is the start of the equality's
template, which guards its call: where it holds, the call gives a value (`callMeans`), and
`symmetry_fact_inv` concludes the rule from the activation literals that guard calls (`Inv`). A `Reflexivity` rule has no blocker, so it can only hold where
its terms are values of their type: `reflexivity_eval` is that case, and the reflexivities stay
the defining equations that `reflexivities` gives.
-/

namespace Inox.Rules

open Eo
open SmtEval
open Smtm
open Inox.Fresh
open Inox.Extend
open Inox.Bridge
open Inox.Model
open Inox.Semantics

set_option linter.unusedSectionVars false

variable [FunTyping] [FunCodes]

section Laws
variable (G : Graph) (O : Oracle) (P : Program) (D : List Data) (S : List Sig)

/-- The equality function `s` says that `a` and `b` are equal: its call on them gives a value
that is true in the model. -/
def EqR (s : Sig) (a b : Value) : Prop :=
  ∃ n v, SRes G O P n s [a, b] v ∧ trV D v = .Boolean true

/-- The laws of the equality functions of `S` named in `eqs`: each has two parameters of one type,
and on the values of that type it is reflexive and transitive up to the translation of values,
and symmetric. -/
structure EqLaws (eqs : List Id) : Prop where
  params : ∀ s ∈ S, s.name ∈ eqs → ∃ T, s.params.map Prod.snd = [T, T]
  refl : ∀ s ∈ S, s.name ∈ eqs → ∀ T a b, s.params.map Prod.snd = [T, T] → HasV D a T →
    HasV D b T → trV D a = trV D b → EqR G O P D s a b
  symm : ∀ s ∈ S, s.name ∈ eqs → ∀ T n a b v, s.params.map Prod.snd = [T, T] → HasV D a T →
    HasV D b T → SRes G O P n s [a, b] v → ∃ m, SRes G O P m s [b, a] v
  trans : ∀ s ∈ S, s.name ∈ eqs → ∀ T a b b' c, s.params.map Prod.snd = [T, T] → HasV D a T →
    HasV D b T → HasV D b' T → HasV D c T → trV D b = trV D b' → EqR G O P D s a b →
    EqR G O P D s b' c → EqR G O P D s a c

end Laws

section Equality
variable {G : Graph} {O : Oracle} {P : Program} {D : List Data} {S : List Sig}

theorem eval_eq_refl (v : SmtValue) : __smtx_model_eval_eq v v = SmtValue.Boolean true := by
  cases v <;> simp [__smtx_model_eval_eq, native_veq]

/-- A call that gives a value has it in the models where the calls agree. -/
theorem eval_of_sres {M : SmtModel} (hcalls : ∀ m, CallsOk G O P D S m M) {s : Sig} (hs : s ∈ S)
    {vs : List Value} {v : Value} {n : Int}
    (hvs : List.Forall₂ (HasV D) vs (s.params.map Prod.snd)) (h : SRes G O P n s vs v) :
    applyAll M (__smtx_model_eval M (.UConst (nm s.name) (s.toDef D).ty)) (vs.map (trV D)) =
      trV D v := by
  rcases h with ⟨hp, h⟩ | ⟨ha, f, xs, rfl, h⟩
  · exact (hcalls n).1 s hs hp [] vs v hvs h
  · exact (hcalls n).2.1 s hs ha f xs v hvs h

/-- The call of a function of two parameters of type `T` to terms whose values are those of values
of `T` has the value that the call gives. -/
theorem eval_call2 {M : SmtModel} (hcalls : ∀ m, CallsOk G O P D S m M) {s : Sig} (hs : s ∈ S)
    {T : Ty} (hT : s.params.map Prod.snd = [T, T]) {a b : Value} (ha : HasV D a T)
    (hb : HasV D b T) {u1 u2 : SmtTerm} (hu1 : __smtx_model_eval M u1 = trV D a)
    (hu2 : __smtx_model_eval M u2 = trV D b) {n : Int} {v : Value}
    (h : SRes G O P n s [a, b] v) :
    __smtx_model_eval M (spine (.UConst (nm s.name) (s.toDef D).ty) [u1, u2]) = trV D v := by
  rw [eval_spine M _ _ rfl]
  have := eval_of_sres hcalls hs (vs := [a, b]) (by rw [hT]; exact .cons ha (.cons hb .nil)) h
  simpa only [List.map_cons, List.map_nil, hu1, hu2] using this

/-- A call of two arguments that gives a value: a call of a function of `S` to terms whose values
are those of values of its parameters' types. -/
theorem called2 {M : SmtModel} {a : native_String} {A : SmtType} {u1 u2 : SmtTerm}
    (h : Called G O P D S M (spine (.UConst a A) [u1, u2])) :
    ∃ s ∈ S, a = nm s.name ∧ A = (s.toDef D).ty ∧ ∃ x y, __smtx_model_eval M u1 = trV D x ∧
      __smtx_model_eval M u2 = trV D y ∧
      List.Forall₂ (HasV D) [x, y] (s.params.map Prod.snd) ∧ ∃ n v, SRes G O P n s [x, y] v := by
  obtain ⟨s, hs, us, vs, hc, hus, hvs, n, v, hres⟩ := h
  have hh := congrArg smtHead hc
  have ha := congrArg smtArgs hc
  simp only [smtHead_spine, smtArgs_spine, smtHead, smtArgs, List.nil_append] at hh ha
  simp only [SmtTerm.UConst.injEq] at hh
  obtain ⟨rfl, rfl⟩ := hh
  subst ha
  match vs, hus, hvs, hres with
  | [x, y], hus, hvs, hres =>
    simp only [List.map_cons, List.map_nil, List.cons.injEq] at hus
    exact ⟨s, hs, rfl, rfl, x, y, hus.1, hus.2.1, hvs, n, v, hres⟩
  | [], hus, _, _ => simp at hus
  | [_], hus, _, _ => simp at hus
  | _ :: _ :: _ :: _, hus, _, _ => simp at hus

theorem hasV_two {x y : Value} {T : Ty} (h : List.Forall₂ (HasV D) [x, y] [T, T]) :
    HasV D x T ∧ HasV D y T := by
  cases h with
  | cons h1 h2 => cases h2 with
    | cons h3 _ => exact ⟨h1, h3⟩

/-- Symmetry: where a call of an equality gives a value, the call with its arguments swapped has
the same value. -/
theorem symmetry_eval {M : SmtModel} (hcalls : ∀ m, CallsOk G O P D S m M) {eqs : List Id}
    (hlaws : EqLaws G O P D S eqs) {a : native_String} {A : SmtType} {u1 u2 : SmtTerm}
    (hname : ∀ s ∈ S, nm s.name = a → s.name ∈ eqs)
    (h : Called G O P D S M (spine (.UConst a A) [u1, u2])) :
    __smtx_model_eval M (spine (.UConst a A) [u1, u2]) =
      __smtx_model_eval M (spine (.UConst a A) [u2, u1]) := by
  obtain ⟨s, hs, rfl, rfl, x, y, hx, hy, hvs, n, v, hres⟩ := called2 h
  have hn := hname s hs rfl
  obtain ⟨T, hT⟩ := hlaws.params s hs hn
  rw [hT] at hvs
  obtain ⟨hxT, hyT⟩ := hasV_two hvs
  obtain ⟨m, hres'⟩ := hlaws.symm s hs hn T n x y v hT hxT hyT hres
  rw [eval_call2 hcalls hs hT hxT hyT hx hy hres, eval_call2 hcalls hs hT hyT hxT hy hx hres']

/-- Reflexivity: a call of an equality to arguments of equal values that are those of values of
its type is true. -/
theorem reflexivity_eval {M : SmtModel} (hcalls : ∀ m, CallsOk G O P D S m M) {eqs : List Id}
    (hlaws : EqLaws G O P D S eqs) {s : Sig} (hs : s ∈ S) (hn : s.name ∈ eqs) {T : Ty}
    (hT : s.params.map Prod.snd = [T, T]) {x y : Value} (hxT : HasV D x T) (hyT : HasV D y T)
    {u1 u2 : SmtTerm} (hx : __smtx_model_eval M u1 = trV D x)
    (hy : __smtx_model_eval M u2 = trV D y)
    (heq : __smtx_model_eval M u1 = __smtx_model_eval M u2) :
    __smtx_model_eval M (spine (.UConst (nm s.name) (s.toDef D).ty) [u1, u2]) =
      SmtValue.Boolean true := by
  obtain ⟨k, w, hres, hw⟩ := hlaws.refl s hs hn T x y hT hxT hyT (hx.symm.trans (heq.trans hy))
  rw [eval_call2 hcalls hs hT hxT hyT hx hy hres, hw]

/-- Transitivity: where two calls of an equality that chain give values and are true, the call
from the first argument of the first to the second argument of the second is true. -/
theorem transitivity_eval {M : SmtModel} (hS : SigOk D S) (hcalls : ∀ m, CallsOk G O P D S m M)
    {eqs : List Id} (hlaws : EqLaws G O P D S eqs) {a : native_String} {A : SmtType}
    {u1 u2 u3 : SmtTerm} (hname : ∀ s ∈ S, nm s.name = a → s.name ∈ eqs)
    (h12 : Called G O P D S M (spine (.UConst a A) [u1, u2]))
    (h23 : Called G O P D S M (spine (.UConst a A) [u2, u3]))
    (hv12 : __smtx_model_eval M (spine (.UConst a A) [u1, u2]) = SmtValue.Boolean true)
    (hv23 : __smtx_model_eval M (spine (.UConst a A) [u2, u3]) = SmtValue.Boolean true) :
    __smtx_model_eval M (spine (.UConst a A) [u1, u3]) = SmtValue.Boolean true := by
  obtain ⟨s, hs, rfl, rfl, x, y, hx, hy, hvs, n, v, hres⟩ := called2 h12
  obtain ⟨s', hs', hss, -, y', z, hy', hz, hvs', n', v', hres'⟩ := called2 h23
  have hss' : s = s' := sig_eq_of_name hS.nodup hs hs' (nm_inj hss)
  subst hss'
  have hn := hname s hs rfl
  obtain ⟨T, hT⟩ := hlaws.params s hs hn
  rw [hT] at hvs hvs'
  obtain ⟨hxT, hyT⟩ := hasV_two hvs
  obtain ⟨hyT', hzT⟩ := hasV_two hvs'
  have e12 : EqR G O P D s x y :=
    ⟨n, v, hres, by rw [← eval_call2 hcalls hs hT hxT hyT hx hy hres]; exact hv12⟩
  have e23 : EqR G O P D s y' z :=
    ⟨n', v', hres', by rw [← eval_call2 hcalls hs hT hyT' hzT hy' hz hres']; exact hv23⟩
  obtain ⟨k, w, hres'', hw⟩ :=
    hlaws.trans s hs hn T x y y' z hT hxT hyT hyT' hzT (hy.symm.trans hy') e12 e23
  rw [eval_call2 hcalls hs hT hxT hzT hx hz hres'', hw]

/-- The clause `(=> q (= eq12 eq21))` of a `Symmetry` rule holds where `q` implies that the call
`eq12` gives a value, as the start of the equality's template does (`callMeans`). -/
theorem symmetry_fact (hty : LogosTyping) {M : SmtModel} (hwf : model_wf M)
    (hcalls : ∀ m, CallsOk G O P D S m M) {eqs : List Id} (hlaws : EqLaws G O P D S eqs)
    {a : native_String} {A : SmtType} {u1 u2 : SmtTerm}
    (hname : ∀ s ∈ S, nm s.name = a → s.name ∈ eqs) {q eq12 eq21 : Term}
    (h12 : __eo_to_smt eq12 = spine (.UConst a A) [u1, u2])
    (h21 : __eo_to_smt eq21 = spine (.UConst a A) [u2, u1])
    (hbool : __smtx_typeof (__eo_to_smt (mkImp q (Extend.mkEq eq12 eq21))) = SmtType.Bool)
    (hq : __smtx_model_eval M (__eo_to_smt q) = SmtValue.Boolean true →
      Called G O P D S M (__eo_to_smt eq12)) :
    __smtx_model_eval M (__eo_to_smt (mkImp q (Extend.mkEq eq12 eq21))) = SmtValue.Boolean true :=
  enables_fact_of_means hty hwf hbool Iff.rfl fun hqv => by
    have hc : Called G O P D S M (spine (.UConst a A) [u1, u2]) := by rw [← h12]; exact hq hqv
    rw [Extend.eo_to_smt_mkEq]
    simp only [__smtx_model_eval]
    rw [h12, h21, ← symmetry_eval hcalls hlaws hname hc]
    exact eval_eq_refl _

/-- `symmetry_fact` where the blocker is the activation literal of a pair of `J`, which guards the
call `eq12`, and the literals of `J` imply that the calls they guard give values (`Inv`), as the
start of the equality's template does. -/
theorem symmetry_fact_inv (hty : LogosTyping) {M : SmtModel} (hwf : model_wf M)
    (hcalls : ∀ m, CallsOk G O P D S m M) {eqs : List Id} (hlaws : EqLaws G O P D S eqs)
    {a : native_String} {A : SmtType} {u1 u2 : SmtTerm}
    (hname : ∀ s ∈ S, nm s.name = a → s.name ∈ eqs) {q eq12 eq21 : Term}
    (h12 : __eo_to_smt eq12 = spine (.UConst a A) [u1, u2])
    (h21 : __eo_to_smt eq21 = spine (.UConst a A) [u2, u1])
    (hbool : __smtx_typeof (__eo_to_smt (mkImp q (Extend.mkEq eq12 eq21))) = SmtType.Bool)
    {J : List (SmtTerm × SmtTerm)} (hJ : Inv G O P D S M J)
    (hq : (__eo_to_smt q, __eo_to_smt eq12) ∈ J) :
    __smtx_model_eval M (__eo_to_smt (mkImp q (Extend.mkEq eq12 eq21))) = SmtValue.Boolean true :=
  symmetry_fact hty hwf hcalls hlaws hname h12 h21 hbool fun hqv => hJ _ hq hqv

end Equality

end Inox.Rules
