import Inox.Lowered.Eval

/-! The equality of tuples whose components are of kinds whose equality the lowering keeps: the
semantics compares them component by component, so they compare as their lowerings do. -/

namespace Inox.Lowered

open Inox.Semantics

variable {O : Oracle} {fuel : Int} {CT : DCodes}

/-- Components of kinds whose equality the lowering keeps compare as their lowerings do. -/
theorem values_eq_ek (hO : O.Sound) {Ps P : Program}
    {T : Id → Option (Id × List Ty × List LK)} {Cd : Id → Value → Prop} {E : Id → Bool}
    {K : Id → Option Id} {C : Codes}
    (hQ : ∀ {e : EK}, e.ok E = true → EqOn O Ps P (VH T Cd K C e)) :
    ∀ {es : List EK} {vs vs' ws ws' : List Value}, es.all (fun e => e.ok E) = true →
      Has T Cd (.tuple (es.map EK.lk)) (.TupleV vs) → Has T Cd (.tuple (es.map EK.lk)) (.TupleV ws) →
      VKs K C (es.map EK.lk) vs vs' CT → VKs K C (es.map EK.lk) ws ws' CT →
      ∃ r, O.values_eq Ps fuel vs ws = .Ok r ∧ O.values_eq P fuel vs' ws' = .Ok r
  | [], [], [], [], [], _, _, _, _, _ => ⟨true, by rw [hO.values_eq], by rw [hO.values_eq]⟩
  | e :: es, v :: vs, v' :: vs', w :: ws, w' :: ws', hok, hv, hw, ⟨rv, rvs⟩, ⟨rw, rws⟩ => by
    simp only [List.all_cons, Bool.and_eq_true] at hok
    cases hv with
    | tupleCons hv1 hvr =>
    cases hw with
    | tupleCons hw1 hwr =>
    obtain ⟨b, e1, e2⟩ := hQ hok.1 (fuel := fuel) (lk_vh hv1 rv) (lk_vh hw1 rw)
    rw [hO.values_eq, hO.values_eq (P := P)]
    simp only [e1, e2]
    cases b
    · exact ⟨false, by simp, by simp⟩
    · simp only [dite_true]
      exact values_eq_ek hO hQ hok.2 hvr hwr rvs rws
  | [], _ :: _, _, _, _, _, hv, _, _, _ | [], [], _ :: _, _, _, _, _, _, h, _
  | [], [], [], _ :: _, _, _, _, hw, _, _ | [], [], [], [], _ :: _, _, _, _, _, h
  | _ :: _, [], _, _, _, _, hv, _, _, _ | _ :: _, _ :: _, [], _, _, _, _, _, h, _
  | _ :: _, _ :: _, _ :: _, [], _, _, _, hw, _, _
  | _ :: _, _ :: _, _ :: _, _ :: _, [], _, _, _, _, h => by
    first
    | (cases hv) | (cases hw) | (simp [VKs] at h)

/-- Tuples whose components are of kinds whose equality the lowering keeps compare as their
lowerings do. -/
theorem tupeq_ek (hO : O.Sound) {Ps P : Program}
    {T : Id → Option (Id × List Ty × List LK)} {Cd : Id → Value → Prop} {E : Id → Bool}
    {K : Id → Option Id} {C : Codes}
    (hQ : ∀ {e : EK}, e.ok E = true → EqOn O Ps P (VH T Cd K C e)) {es : List EK}
    (hok : es.all (fun e => e.ok E) = true) {a a' b b' : Value}
    (ha : Has T Cd (.tuple (es.map EK.lk)) a) (hb : Has T Cd (.tuple (es.map EK.lk)) b)
    (ra : VK K C (.tuple (es.map EK.lk)) a a' CT) (rb : VK K C (.tuple (es.map EK.lk)) b b' CT) :
    ∃ r, O.value_eq Ps fuel a b = .Ok r ∧ O.value_eq P fuel a' b' = .Ok r := by
  cases a <;> cases a' <;> simp only [VK] at ra <;> try (cases ra; done)
  all_goals cases b <;> cases b' <;> simp only [VK] at rb <;> try (cases rb; done)
  all_goals (try (cases ha; done)) <;> (try (cases hb; done))
  rename_i vs vs' ws ws'
  rw [hO.value_eq, hO.value_eq (P := P)]
  exact values_eq_ek hO hQ hok ha hb ra rb

end Inox.Lowered
