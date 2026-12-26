/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.PolLink
import all Inox.FEval
import all Inox.Semantics

@[expose] public section

/-!
# The calls of lemmas

A lemma of the input is a function whose body is a proposition under assumptions and bindings: its
call gives a proposition (`PropV`), whose truth is what the lemma states. The query keeps the lemma
as a function of Booleans whose body assumes, as one proposition `q'`, what the lemma's body
states, and gives `true`: `PropAssume q' (BooleanLiteral true)`. Where the body of the lemma is
lowered to `q'` by `PolLow` at a polarity, a call of the lemma of the input that holds (or fails)
is one of the query that gives `true` (or is stuck) at any fuel from `1` on (`lemma_call_true`,
`lemma_call_false`). This holds for any proposition that a lemma states.
-/

namespace Inox.Joined

open Inox.Semantics Inox.FMono Inox.Bridge
open Inox.Encoded (FunIn)

set_option linter.unusedSectionVars false

section Calls
variable {Gs G : Graph} {O : Oracle} {P Pq : Program}

/-- A call of a function that holds or fails, read as a proposition, has a body that holds or fails,
at the same fuel, in the environment that binds the parameters to the values. -/
theorem ctruth_body_ftruth (hO : O.Sound) {f : Id} {tparams params : List Id} {b : Expr}
    (hGf : Gs f = none) (hFI : FunIn f tparams params b P) (hb : propForm b = false) {n : Int}
    {tps : List Ty} {tenv : List TypeBinding} {vs : List Value} {r : Bool}
    (h : ctruthA (asmC Gs O P) Gs O P n f tps tenv vs = .Ok r) :
    ∃ bs, bind_all params vs = .Ok bs ∧
      ftruth Gs O P n (.Env (bind_types tparams tps tenv) bs) b = .Ok r := by
  obtain ⟨hpos, bs, v, hbs, hbody, hread⟩ := PredLow.ctruthA_body hGf hFI h
  refine ⟨bs, hbs, ?_⟩
  rw [ftruthA_leaf _ _ _ _ _ _ hb,
    (feval_mono_allA hO (Asm.Le.refl _) (by omega : n - 1 ≤ n) b _).ok hbody]
  simpa only [show ¬ n ≤ 0 by omega, ↓reduceIte] using hread

/-- The call of a lemma of the query, whose body assumes `q'` and gives `true`, at any fuel from `1`
on: it gives `true` where `q'` holds. -/
theorem qlemma_call_true (hO : O.Sound) {g : Id} {tq pq : List Id} {q' : Expr}
    (hGg : G g = none) (hFI : FunIn g tq pq (.PropAssume q' (.BooleanLiteral true)) Pq)
    {tps : List Ty} {tenv : List TypeBinding} {vs : List Value} {bs : List Binding}
    (hbs : bind_all pq vs = .Ok bs)
    (hq : EvAt (fun m => ftruth G O Pq m (.Env (bind_types tq tps tenv) bs) q') true)
    {m : Int} (hm : 0 < m) : fcall G O Pq m g tps tenv vs = .Ok (.BoolV true) := by
  obtain ⟨N, hN⟩ := hq
  rw [fcallA_fun' hGg hFI hm tps tenv hbs, fevalA,
    (asmC_as_iff hO).2 ⟨N, hN N (le_refl _)⟩, fevalA]

/-- The call of a lemma of the query, at any fuel from `1` on, is stuck where `q'` fails. -/
theorem qlemma_call_false (hO : O.Sound) {g : Id} {tq pq : List Id} {q' : Expr}
    (hGg : G g = none) (hFI : FunIn g tq pq (.PropAssume q' (.BooleanLiteral true)) Pq)
    {tps : List Ty} {tenv : List TypeBinding} {vs : List Value} {bs : List Binding}
    (hbs : bind_all pq vs = .Ok bs)
    (hq : EvAt (fun m => ftruth G O Pq m (.Env (bind_types tq tps tenv) bs) q') false)
    {m : Int} (hm : 0 < m) : fcall G O Pq m g tps tenv vs = .Stuck := by
  obtain ⟨N, hN⟩ := hq
  rw [fcallA_fun' hGg hFI hm tps tenv hbs, fevalA,
    (asmC_as_iff hO).2 ⟨N, hN N (le_refl _)⟩]

end Calls

namespace PolLow

variable {C : Type} {K : PolLow C} {Gs G : Graph} {O : Oracle} {P Pq : Program}

/-- A call of a lemma of the input that holds or fails (`r`), whose body is lowered, at the
polarity `r`, to the condition `q'` of the lemma of the query, in a context that relates the
environments of the bodies: the call of the query gives `true` (`r = true`) or is stuck
(`r = false`) at any fuel from `1` on. -/
theorem lemma_call (hO : O.Sound) (hK : K.Ok Gs G O P Pq) {f g : Id}
    {tparams params tq pq : List Id} {body q' : Expr} (hGf : Gs f = none)
    (hFI : FunIn f tparams params body P) (hb : propForm body = false) (hGg : G g = none)
    (hFQ : FunIn g tq pq (.PropAssume q' (.BooleanLiteral true)) Pq)
    {vs vs' : List Value} {tps tps' : List Ty} {tenv tenv' : List TypeBinding} {bs' : List Binding}
    (hbs' : bind_all pq vs' = .Ok bs') {γ : C} {N : Nat} {r : Bool}
    (hInv : ∀ bs, bind_all params vs = .Ok bs →
      K.Inv γ (.Env (bind_types tparams tps tenv) bs) (.Env (bind_types tq tps' tenv') bs'))
    (hlow : K.low N γ r body q' = true) {n : Int}
    (h : ctruthA (asmC Gs O P) Gs O P n f tps tenv vs = .Ok r) {m : Int} (hm : 0 < m) :
    fcall G O Pq m g tps' tenv' vs' = if r then .Ok (.BoolV true) else .Stuck := by
  obtain ⟨bs, hbs, hbody⟩ := ctruth_body_ftruth hO hGf hFI hb h
  have hq := sound hO hK (hInv bs hbs) hlow hbody
  cases r
  · exact qlemma_call_false hO hGg hFQ hbs' hq hm
  · exact qlemma_call_true hO hGg hFQ hbs' hq hm

/-- A call of a lemma of the input that holds, read as a predicate (`ptruth`): the call of the query
gives `true` at any fuel from `1` on. -/
theorem lemma_ptruth (hO : O.Sound) (hK : K.Ok Gs G O P Pq) {f g : Id}
    {tparams params tq pq : List Id} {body q' : Expr} (hGf : Gs f = none)
    (hFI : FunIn f tparams params body P) (hb : propForm body = false) (hGg : G g = none)
    (hFQ : FunIn g tq pq (.PropAssume q' (.BooleanLiteral true)) Pq)
    {vs vs' : List Value} {tps' : List Ty} {tenv' : List TypeBinding} {bs' : List Binding}
    (hbs' : bind_all pq vs' = .Ok bs') {γ : C} {N : Nat} {tenv : List TypeBinding}
    (hInv : ∀ bs, bind_all params vs = .Ok bs →
      K.Inv γ (.Env (bind_types tparams [] tenv) bs) (.Env (bind_types tq tps' tenv') bs'))
    (hlow : K.low N γ true body q' = true) {n : Int}
    (h : ctruthA (asmC Gs O P) Gs O P n f [] tenv vs = .Ok true) {m : Int} (hm : 0 < m) :
    fcall G O Pq m g tps' tenv' vs' = .Ok (.BoolV true) :=
  lemma_call hO hK hGf hFI hb hGg hFQ hbs' hInv hlow h hm

/-- The lemmas of a table `lemmas` from functions of the input to functions of the query (with data
`ks` of each, such as the kinds of their parameters) whose bodies are lowered to the conditions of
the query's lemmas at both polarities, for arguments related by `R ks`: a call of a lemma of the
input that holds or fails (`r`, read as a proposition from its result) is one of the query that
gives `true` or is stuck at any fuel from `1` on. -/
theorem lemmas_sound {α : Type} (hO : O.Sound) (hK : K.Ok Gs G O P Pq)
    {lemmas : Id → Option (Id × α)} {R : α → List Value → List Value → Prop}
    (hL : ∀ f g ks, lemmas f = some (g, ks) → ∃ tparams params body tq pq q', Gs f = none ∧
      FunIn f tparams params body P ∧ propForm body = false ∧ G g = none ∧
      FunIn g tq pq (.PropAssume q' (.BooleanLiteral true)) Pq ∧
      ∀ vs vs', R ks vs vs' → ∀ (tps tps' : List Ty) (tenv tenv' : List TypeBinding),
        ∃ bs' γ, bind_all pq vs' = .Ok bs' ∧
          (∀ bs, bind_all params vs = .Ok bs →
            K.Inv γ (.Env (bind_types tparams tps tenv) bs) (.Env (bind_types tq tps' tenv') bs')) ∧
          ∀ r, ∃ N, K.low N γ r body q' = true)
    {f g : Id} {ks : α} (hf : lemmas f = some (g, ks)) {vs vs' : List Value} (hR : R ks vs vs')
    (tps tps' : List Ty) (tenv tenv' : List TypeBinding) {n : Int} {r : Bool}
    (h : leafT (fcall Gs O P n f tps tenv vs) (fun t penv =>
      if n ≤ 0 then .OutOfFuel else if propForm t then ftruth Gs O P (n - 1) penv t
      else .Stuck) = .Ok r) {m : Int} (hm : 0 < m) :
    fcall G O Pq m g tps' tenv' vs' = if r then .Ok (.BoolV true) else .Stuck := by
  obtain ⟨tparams, params, body, tq, pq, q', hGf, hFI, hb, hGg, hFQ, hrel⟩ := hL f g ks hf
  obtain ⟨bs', γ, hbs', hInv, hlow⟩ := hrel vs vs' hR tps tps' tenv tenv'
  obtain ⟨N, hN⟩ := hlow r
  exact lemma_call hO hK hGf hFI hb hGg hFQ hbs' hInv hN h hm

end PolLow

end Inox.Joined
