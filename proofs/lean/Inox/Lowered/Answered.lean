/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Lowered.Check
import all Inox.Semantics

@[expose] public section


/-!
# Calls that the graph answers where they have a value in the input

A value of a call in the lowered program needn't come from one in the input: the lowering takes the
values of the input to those of the lowered program and says nothing of the calls that have none.
The solver unfolds the body of a function called on a value of a quotient that is built in place with
the representation that the value is built from, which is only right where the call in the input has a
value. So the graph `ansGraph` answers the functions `A` of the lowered program by their results there
(on the graph `G`), but only on what arguments are lowered to on which a function of the input that is
lowered to them has a value. The calls of the input are lowered to calls of these functions as before
(`ansGraph_call`, `source_ansGraph`), and a value of such a call comes from one in the input
(`ansGraph_ok`).
-/

namespace Inox.Lowered
open Inox.Semantics

section
variable (Gs G : Graph) (O : Oracle) (Ps P : Program) (S : LSig) (C : Codes) (Cd : Vals) (CT : DCodes)

/-- A function of the input that is lowered to `g` has a value on arguments that are lowered to `vs'`. -/
def FromInput (g : Id) (vs' : List Value) : Prop :=
  ∃ f o ks k Θ tps tenv vs n v, S.funs f o = some (g, ks, k) ∧ TyOk O Θ (.Env tenv []) ∧
    (∀ θ, o = some θ → TysAt Θ tps θ) ∧ Has S.kinds Cd (.tuple ks) (.TupleV vs) ∧
    VKs S.cmap C ks vs vs' CT ∧ fcall Gs O Ps n f tps tenv vs = .Ok v

open Classical in
/-- The graph `G`, but for the functions `A` of the lowered program, which it answers by the results that
they have on `G`, on the arguments of calls of the input that have a value. -/
noncomputable def ansGraph (A : Id → Bool) : Graph where
  call g := if A g then some fun vs' =>
      if h : FromInput Gs O Ps S C Cd CT g vs' ∧ ∃ w m, fcall G O P m g [] [] vs' = .Ok w then
        .Ok h.2.choose
      else if ∃ m, fcall G O P m g [] [] vs' = .Stuck then .Stuck else .OutOfFuel
    else G g
  app := G.app
  sel := G.sel

/-- The calls of the functions of the input that are lowered to those of `A` are lowered on `G`. -/
def CallsLowered (A : Id → Bool) : Prop :=
  ∀ f o g ks k, S.funs f o = some (g, ks, k) → A g = true → ∀ Θ tps tenv vs vs',
    TyOk O Θ (.Env tenv []) → (∀ θ, o = some θ → TysAt Θ tps θ) →
    Has S.kinds Cd (.tuple ks) (.TupleV vs) → VKs S.cmap C ks vs vs' CT → ∀ n,
      (∀ v, fcall Gs O Ps n f tps tenv vs = .Ok v →
        Has S.kinds Cd k v ∧ ∃ v' m, VK S.cmap C k v v' CT ∧ fcall G O P m g [] [] vs' = .Ok v') ∧
      (partialFns Ps = true → S.isPartial = true → fcall Gs O Ps n f tps tenv vs = .Stuck → ∃ m, fcall G O P m g [] [] vs' = .Stuck)
end

variable {Gs G : Graph} {O : Oracle} {Ps P : Program} {S : LSig} {C : Codes} {Cd : Vals} {CT : DCodes}
  {A : Id → Bool}

instance [h : G.Unfolds] : (ansGraph Gs G O Ps P S C Cd CT A).Unfolds := ⟨h.app, fun _ _ => rfl, fun _ => rfl⟩

instance [h : G.Reads] : (ansGraph Gs G O Ps P S C Cd CT A).Reads := ⟨h.sel⟩

theorem ansGraph_none {g : Id} (h : A g = false) : ansGraph Gs G O Ps P S C Cd CT A g = G g := by
  simp [ansGraph, h]

/-- A value that the graph answers comes from a call of the input, and is the value on `G`. -/
theorem ansGraph_ok {g : Id} (h : A g = true) : ∃ gg, ansGraph Gs G O Ps P S C Cd CT A g = some gg ∧
    ∀ vs' w, gg vs' = .Ok w →
      FromInput Gs O Ps S C Cd CT g vs' ∧ ∃ m, fcall G O P m g [] [] vs' = .Ok w := by
  refine ⟨_, by simp only [ansGraph, h, ite_true]; rfl, fun vs' w hw => ?_⟩
  split at hw
  · next h1 => cases hw; exact ⟨h1.1, h1.2.choose_spec⟩
  · split at hw <;> cases hw

/-- The calls of the input that are lowered to calls of a function that the graph answers. -/
theorem ansGraph_call (hO : O.Sound) (hL : CallsLowered Gs G O Ps P S C Cd CT A) {f g : Id}
    {o : Option (List Ty)} {ks : List LK} {k : LK} (hf : S.funs f o = some (g, ks, k))
    (h : A g = true) :
    AnsCall S.isPartial Gs (ansGraph Gs G O Ps P S C Cd CT A) O Ps S.kinds Cd S.cmap C CT f o g ks k := by
  refine ⟨_, by simp only [ansGraph, h, ite_true]; rfl, fun Θ tps tenv vs vs' hT hθ hv hvs n => ?_⟩
  obtain ⟨h1, h2⟩ := hL f o g ks k hf h Θ tps tenv vs vs' hT hθ hv hvs n
  refine ⟨fun v hc => ?_, fun hp hsp hc => ?_⟩
  · obtain ⟨hk, v', m, hvk, hm⟩ := h1 v hc
    refine ⟨hk, v', hvk, ?_⟩
    have hF : FromInput Gs O Ps S C Cd CT g vs' ∧ ∃ w m, fcall G O P m g [] [] vs' = .Ok w :=
      ⟨⟨f, o, ks, k, Θ, tps, tenv, vs, n, v, hf, hT, hθ, hv, hvs, hc⟩, v', m, hm⟩
    rw [dite_eq_left hF]
    obtain ⟨m', hm'⟩ := hF.2.choose_spec
    have e := (Inox.FMono.fcall_mono_all hO (Int.le_max_left m m') _ _ _ _).ok hm
    rw [(Inox.FMono.fcall_mono_all hO (Int.le_max_right m m') _ _ _ _).ok hm'] at e
    exact e
  · obtain ⟨m, hm⟩ := h2 hp hsp hc
    have hF : ¬ (FromInput Gs O Ps S C Cd CT g vs' ∧ ∃ w m, fcall G O P m g [] [] vs' = .Ok w) := by
      rintro ⟨-, w, m', hm'⟩
      have e := (Inox.FMono.fcall_mono_all hO (Int.le_max_left m m') _ _ _ _).stuck hm
      rw [(Inox.FMono.fcall_mono_all hO (Int.le_max_right m m') _ _ _ _).ok hm'] at e
      cases e
    rw [dite_eq_right hF, ite_eq_left ⟨m, hm⟩]

/-- What the lowering needs of the functions that no graph of the input answers, on a graph that
answers those of `A`. -/
theorem ansGraph_calls (hO : O.Sound) (hL : CallsLowered Gs G O Ps P S C Cd CT A)
    (hG : ∀ f o g ks k, S.funs f o = some (g, ks, k) → Gs f = none → G g = none) :
    ∀ f o g ks k, S.funs f o = some (g, ks, k) → Gs f = none →
      ansGraph Gs G O Ps P S C Cd CT A g = none ∨
        AnsCall S.isPartial Gs (ansGraph Gs G O Ps P S C Cd CT A) O Ps S.kinds Cd S.cmap C CT f o g ks k := by
  intro f o g ks k hf hn
  cases h : A g with
  | false => exact .inl (by rw [ansGraph_none h, hG f o g ks k hf hn])
  | true => exact .inr (ansGraph_call hO hL hf h)

/-- The graph answers what `G` does where `G` answers none of the functions of `A`. -/
theorem ansGraph_some (hA : ∀ g, A g = true → G g = none) {g : Id}
    {gg : List Value → Result Value} (h : G g = some gg) :
    ansGraph Gs G O Ps P S C Cd CT A g = some gg := by
  rw [ansGraph_none, h]
  cases e : A g with
  | false => rfl
  | true => rw [hA g e] at h; cases h

/-- The graph that answers the functions of `A` is one of the source, where the guards of the parameters of
quantifiers, which may call these, hold on it as the types say (`hq`). -/
theorem source_ansGraph (hA : ∀ g, A g = true → G g = none) (h : Source Gs G O Ps P S C Cd CT)
    (hl : ∀ f, S.lemmas f = none)
    (hc : S.invSep = true → InvSound Gs (ansGraph Gs G O Ps P S C Cd CT A) O Ps P S C Cd CT)
    (hq : QTysOk (ansGraph Gs G O Ps P S C Cd CT A) O Ps P S C Cd CT)
    (hip : ∀ c, S.invPred c = none) :
    Source Gs (ansGraph Gs G O Ps P S C Cd CT A) O Ps P S C Cd CT where
  inl := h.inl
  inv := h.inv
  ans f o g ks k hs hf hg :=
    let ⟨gg, h1, h2⟩ := h.ans f o g ks k hs hf hg
    ⟨gg, ansGraph_some hA h1, h2⟩
  lem f _ _ h := by simp [hl f] at h
  holds := h.holds
  keeps := h.keeps
  good := h.good
  pre := h.pre
  call := hc
  own := h.own
  abs c tps g s k ha :=
    let ⟨h1, h2, gg, h3, h4⟩ := h.abs c tps g s k ha
    ⟨h1, h2, gg, ansGraph_some hA h3, h4⟩
  part c tps g s k ha hp :=
    let ⟨gg, h1, h2⟩ := h.part c tps g s k ha hp
    ⟨gg, ansGraph_some hA h1, h2⟩
  partOk := h.partOk
  read := h.read
  selRead := h.selRead
  qty := hq
  uconst f θ c g k hu hg :=
    let ⟨gc, h1, h2⟩ := h.uconst f θ c g k hu hg
    ⟨gc, ansGraph_some hA h1, h2⟩
  invP := invPOk_none hip

end Inox.Lowered
