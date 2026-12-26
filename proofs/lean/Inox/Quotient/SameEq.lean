/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Quotient.Chosen
import all Inox.Semantics

@[expose] public section


/-!
# Values that can't be told apart are equal where they are compared

`SameV` relates values that hold equal ones at the same places, functions included. On values of
a shape, which hold no function that is compared, it is the equality of the semantics
(`sameV_veq`): a program respects the equality of its quotients when it respects `SameV`, and
two such values are lowered to the same one, up to the equality of the lowered program.
-/

namespace Inox.Quotient
open Inox.Semantics Inox.Bridge

section
variable {O : Oracle} {P : Program} {F : Id → List Ty → Option (List Shape)}
  {Rep : Id → List Ty → Value → Prop}

theorem listEqB_pairs {e : Value → Value → Bool} : ∀ {ps : List (Value × Value)},
    (∀ p ∈ ps, e p.1 p.2 = true) → listEqB e (ps.map (·.1)) (ps.map (·.2)) = true
  | [], _ => rfl
  | p :: ps, h => by
    have ih := listEqB_pairs fun q hq => h q (List.mem_cons_of_mem _ hq)
    simp only [listEqB, List.map_cons, List.zip_cons_cons, List.all_cons, Bool.and_eq_true] at ih ⊢
    exact ⟨h p List.mem_cons_self, ih⟩

theorem zip_pairs {ps : List (Value × Value)} {p : Value × Value}
    (h : p ∈ (ps.map (·.1)).zip (ps.map (·.2))) : p ∈ ps := by
  induction ps with
  | nil => cases h
  | cons q ps ih =>
    rcases List.mem_cons.1 h with rfl | h
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih h)

/-- The comparison of lists of values, position by position, where each is equal to the other. -/
theorem values_pairs (hO : O.SoundRest) {ps : List (Value × Value)}
    (h : ∀ p ∈ ps, Veq O P p.1 p.2 true) :
    Ev (fun n => O.values_eq P n (ps.map (·.1)) (ps.map (·.2))) true := by
  have := ev_values_eq hO (P := P) (eqB O P) (xs := ps.map (·.1)) (ys := ps.map (·.2)) (by simp)
    fun p hp => veq_eqB ⟨_, h p (zip_pairs hp)⟩
  have e := listEqB_pairs (e := eqB O P) fun p hp => eqB_of_veq (h p hp)
  simp only [listEqB] at e
  rwa [e] at this

/-- Values of a shape that can't be told apart are equal. -/
theorem sameV_veq (hO : O.Sound) (hL : Laws O P Rep) (hResp : O.Respects) (hs : RespRep P Rep)
    (hE : ∀ c f tps x y, sort_equality P c = some f → Rep f tps x → Rep f tps y → SameV O P x y →
      ∃ n, call O P false n f tps [] [x, y] = .Ok (.BoolV true)) :
    ∀ {v w : Value}, SameV O P v w → ∀ {T : Shape}, HasS O P F Rep T v → HasS O P F Rep T w →
      Veq O P v w true := by
  intro v w h
  have hR := hO.toSoundRest
  -- what equal values of a shape compare to
  have rg : ∀ {S : Shape} {x y z : Value}, HasS O P F Rep S x → HasS O P F Rep S y →
      HasS O P F Rep S z → Veq O P y z true → eqB O P x y = eqB O P x z := by
    intro S x y z hx hy hz hyz
    obtain ⟨r, hr⟩ := veq_total hO hL hx hy
    rw [eqB_of_veq hr, eqB_of_veq (veq_congr_right hO hL hy hz hx hyz hr)]
  have tot : ∀ {S : Shape} {x y : Value}, HasS O P F Rep S x → HasS O P F Rep S y →
      Veq O P x y (eqB O P x y) := fun hx hy => veq_eqB (veq_total hO hL hx hy)
  have eqOn : ∀ S, EquivOn (HasS O P F Rep S) (eqB O P) := fun S =>
    equivOn_of fun a b c ha hb hc => tri_of_shape hO hL ha hb hc
  induction h with
  | refl v => intro T hv _; exact veq_refl hO hL hv
  | eq h => intro T _ _; exact h
  | code h1 _ h2 ih =>
    intro T hv hw
    exact (veq_class hResp h1 h2.symm).2
      (ih ((hasS_class hResp hs h1).1 hv) ((hasS_class hResp hs h2).2 hw))
  | @tuple ps hp ih =>
    intro T hv hw
    cases hv with
    | base h => simp [baseKind] at h
    | tuple l1 h1 =>
    cases hw with | tuple l2 h2 =>
    have := values_pairs (P := P) hR fun p hm => by
      obtain ⟨S, s1, s2⟩ := zip_common l1 l2 h1 h2 p
        (by rw [List.zip_map']; exact List.mem_map.2 ⟨p, hm, rfl⟩)
      exact ih p hm s1 s2
    simpa only [Veq, ve_tuple hR] using this
  | @adt c tps ps hp ih =>
    intro T hv hw
    generalize hx : ps.map (·.1) = xs at hv
    generalize hy : ps.map (·.2) = ys at hw
    cases hv with
    | base h => simp [baseKind] at h
    | adt s1 e1 f1 l1 h1 =>
      cases hw with
      | quot _ e2 _ => rw [e1] at e2; cases e2
      | adt s2 e2 f2 l2 h2 =>
        rw [f1] at f2; cases f2
        subst hx hy
        have := values_pairs (P := P) hR fun p hm => by
          obtain ⟨S, s1, s2⟩ := zip_common l1 l2 h1 h2 p
            (by rw [List.zip_map']; exact List.mem_map.2 ⟨p, hm, rfl⟩)
          exact ih p hm s1 s2
        simpa only [Veq, ve_adt_none hR e1, ite_true] using this
    | quot s1 e1 r1 =>
      cases hw with
      | adt _ e2 _ _ _ => rw [e1] at e2; cases e2
      | quot s2 e2 r2 =>
        rw [e1] at e2; cases e2
        cases ps with
        | nil => cases hx
        | cons p ps =>
          simp only [List.map_cons, List.cons.injEq] at hx hy
          obtain ⟨rfl, -⟩ := hx
          obtain ⟨rfl, -⟩ := hy
          exact (veq_quot_true hO e1).2 (hE _ _ _ _ _ e1 r1 r2 (hp p List.mem_cons_self))
  | @set b ps hp ih =>
    intro T hv hw
    cases hv with
    | base h => simp [baseKind] at h
    | @set S _ _ h1 =>
    cases hw with | set h2 =>
    have c1 := fun p (hm : p ∈ ps) => h1 _ (mem_fst hm)
    have c2 := fun p (hm : p ∈ ps) => h2 _ (mem_snd hm)
    have e : setEqB (eqB O P) (ps.map (·.1)) (ps.map (·.1)) =
        setEqB (eqB O P) (ps.map (·.1)) (ps.map (·.2)) := by
      have := setEqB_map (e := eqB O P) (e' := eqB O P) (ps := ps.map fun p => (p.1, p.1)) (qs := ps)
        (fun p hm q hq => by
          obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hm
          exact rg (c1 p hp) (c1 q hq) (c2 q hq) (ih q hq (c1 q hq) (c2 q hq)))
        (fun q hq p hm => by
          obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hm
          exact (eqOn S).eucl _ _ _ (c1 q hq) (c2 q hq) (c1 p hp)
            (eqB_of_veq (ih q hq (c1 q hq) (c2 q hq))))
      simpa only [List.map_map, Function.comp_def] using this
    rw [setEqB_refl (eqOn S) h1] at e
    rw [e]
    exact veq_set hR (eqB O P) fun x hx y hy =>
      tot ((List.mem_append.1 hx).elim (h1 x) (h2 x)) ((List.mem_append.1 hy).elim (h1 y) (h2 y))
  | @bag b ps hp ih =>
    intro T hv hw
    cases hv with
    | base h => simp [baseKind] at h
    | @bag S _ _ h1 d1 =>
    cases hw with | bag h2 d2 =>
    have c1 := fun p (hm : p ∈ ps) => h1 p.1.1 p.2 (List.mem_map.2 ⟨p, hm, rfl⟩)
    have c2 := fun p (hm : p ∈ ps) => h2 p.1.2 p.2 (List.mem_map.2 ⟨p, hm, rfl⟩)
    have e : bagEqB (eqB O P) (bagL ps) (bagL ps) = bagEqB (eqB O P) (bagL ps) (bagR ps) := by
      have g1 : subBagB (eqB O P) (bagL ps) (bagL ps) = subBagB (eqB O P) (bagR ps) (bagL ps) := by
        have := subBagB_map (e := eqB O P) (e' := eqB O P) (qs := ps)
          (ps := ps.map fun p => ((p.1.1, p.1.1), p.2)) (fun p hm q hq => by
            obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hm
            exact (eqOn S).eucl _ _ _ (c1 q hq) (c2 q hq) (c1 p hp)
              (eqB_of_veq (ih q hq (c1 q hq) (c2 q hq))))
        simpa only [bagL, bagR, List.map_map, Function.comp_def] using this
      have g2 : subBagB (eqB O P) (bagL ps) (bagL ps) = subBagB (eqB O P) (bagL ps) (bagR ps) := by
        have := subBagB_map (e := eqB O P) (e' := eqB O P)
          (qs := ps.map fun p => ((p.1.1, p.1.1), p.2)) (ps := ps) (fun p hm q hq => by
            obtain ⟨q, hp, rfl⟩ := List.mem_map.1 hq
            exact rg (c1 q hp) (c1 p hm) (c2 p hm) (ih p hm (c1 p hm) (c2 p hm)))
        simpa only [bagL, bagR, List.map_map, Function.comp_def] using this
      unfold bagEqB; rw [← g1, ← g2]
    rw [bagEqB_refl (eqOn S) h1 (bagDistinct_of hO d1)] at e
    rw [e]
    refine veq_bag hR (eqB O P) fun x hx y hy => tot (S := S) ?_ ?_
    · exact (List.mem_append.1 hx).elim (fun h => let ⟨n, hn⟩ := mem_bag_elems' h; h1 x n hn)
        fun h => let ⟨n, hn⟩ := mem_bag_elems' h; h2 x n hn
    · exact (List.mem_append.1 hy).elim (fun h => let ⟨n, hn⟩ := mem_bag_elems' h; h1 y n hn)
        fun h => let ⟨n, hn⟩ := mem_bag_elems' h; h2 y n hn
  | @map k v ps d d' _ _ _ ihk ihv ihd =>
    intro T hv hw
    cases hv with
    | base h => simp [baseKind] at h
    | @map A B _ _ _ _ k1 v1 h1 i1 =>
    cases hw with | map k2 v2 h2 =>
    have ck1 := fun p (hm : p ∈ ps) => k1 p.1.1 p.2.1 (List.mem_map.2 ⟨p, hm, rfl⟩)
    have ck2 := fun p (hm : p ∈ ps) => k2 p.1.2 p.2.2 (List.mem_map.2 ⟨p, hm, rfl⟩)
    have cv1 := fun p (hm : p ∈ ps) => v1 p.1.1 p.2.1 (List.mem_map.2 ⟨p, hm, rfl⟩)
    have cv2 := fun p (hm : p ∈ ps) => v2 p.1.2 p.2.2 (List.mem_map.2 ⟨p, hm, rfl⟩)
    have ek := fun p (hm : p ∈ ps) => ihk p hm (ck1 p hm) (ck2 p hm)
    have ev := fun p (hm : p ∈ ps) => ihv p hm (cv1 p hm) (cv2 p hm)
    have ed := ihd h1 h2
    let D : (Value × Value) × (Value × Value) → (Value × Value) × (Value × Value) :=
      fun p => ((p.1.1, p.1.1), (p.2.1, p.2.1))
    have mL : mapL (ps.map D) = mapL ps := by simp [mapL, D, Function.comp_def]
    have mR : mapR (ps.map D) = mapL ps := by simp [mapL, mapR, D, Function.comp_def]
    have hv : ∀ v w, (v = (d, d) ∨ ∃ p ∈ ps.map D, v = p.2) → (w = (d, d') ∨ ∃ q ∈ ps, w = q.2) →
        eqB O P v.1 w.1 = eqB O P v.2 w.2 := by
      have side : ∀ v, (v = (d, d) ∨ ∃ p ∈ ps.map D, v = p.2) → v.2 = v.1 ∧ HasS O P F Rep B v.1 := by
        rintro v (rfl | ⟨p, hp, rfl⟩)
        · exact ⟨rfl, h1⟩
        · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp; exact ⟨rfl, cv1 q hq⟩
      intro v w h h'
      obtain ⟨e1, s1⟩ := side v h
      rw [e1]
      rcases h' with rfl | ⟨q, hq, rfl⟩
      · exact rg s1 h1 h2 ed
      · exact rg s1 (cv1 q hq) (cv2 q hq) (ev q hq)
    have lk := fun q (hq : q ∈ ps) k (hk : HasS O P F Rep A k) =>
      (eqOn A).eucl _ _ k (ck1 q hq) (ck2 q hq) hk (eqB_of_veq (ek q hq))
    have g1 := sameEntriesB_map (e := eqB O P) (e' := eqB O P) (ps := ps.map D) (qs := ps) hv
      (ks := ps.map D) fun k hk => by
        obtain ⟨k, hk', rfl⟩ := List.mem_map.1 hk
        refine ⟨fun p hp => ?_, fun q hq => lk q hq _ (ck1 k hk')⟩
        obtain ⟨p, -, rfl⟩ := List.mem_map.1 hp; rfl
    have g2 := sameEntriesB_map (e := eqB O P) (e' := eqB O P) (ps := ps.map D) (qs := ps) hv
      (ks := ps) fun k hk => by
        refine ⟨fun p hp => ?_, fun q hq => ?_⟩
        · obtain ⟨p, hp', rfl⟩ := List.mem_map.1 hp
          exact rg (ck1 p hp') (ck1 k hk) (ck2 k hk) (ek k hk)
        · rw [lk q hq _ (ck1 k hk)]
          exact rg (ck2 q hq) (ck1 k hk) (ck2 k hk) (ek k hk)
    rw [mL, mR] at g1 g2
    have e : mapEqC (eqB O P) (keyN A) (mapL ps) d (mapL ps) d =
        mapEqC (eqB O P) (keyN A) (mapL ps) d (mapR ps) d' := by
      unfold mapEqC; rw [← g1, ← g2, ← rg h1 h1 h2 ed, (eqOn B).refl d h1, Bool.true_or, Bool.true_or]
    have m1 : MapIn (HasS O P F Rep A) (HasS O P F Rep B) (mapL ps) := fun x v h => ⟨k1 x v h, v1 x v h⟩
    rw [mapEqC_refl (eqOn B) m1 h1] at e
    rw [e]
    have cv : ∀ a, MapVal (mapL ps ++ mapR ps) d a ∨ MapVal (mapL ps ++ mapR ps) d' a →
        HasS O P F Rep B a := by
      rintro a ((rfl | ⟨x, hx⟩) | (rfl | ⟨x, hx⟩))
      · exact h1
      · exact (List.mem_append.1 hx).elim (v1 _ _) (v2 _ _)
      · exact h2
      · exact (List.mem_append.1 hx).elim (v1 _ _) (v2 _ _)
    refine veq_map hR (eqB O P) (countIs_of_keysOk i1) (fun x _ hx y _ hy => tot (S := A) ?_ ?_)
      fun a b ha hb => tot (S := B) (cv a ha) (cv b hb)
    · exact (List.mem_append.1 hx).elim (k1 _ _) (k2 _ _)
    · exact (List.mem_append.1 hy).elim (k1 _ _) (k2 _ _)
  | @lookups k v k' v' xs ys d d' N C _ hx hy hN _ _ ihd ihg =>
    intro T hv hw
    cases hv with
    | base h => simp [baseKind] at h
    | @map A B _ _ _ _ k1 v1 h1 i1 =>
    cases hw with | map k2 v2 h2 =>
    have m1 : MapIn (HasS O P F Rep A) (HasS O P F Rep B) xs := fun x v h => ⟨k1 x v h, v1 x v h⟩
    have m2 : MapIn (HasS O P F Rep A) (HasS O P F Rep B) ys := fun x v h => ⟨k2 x v h, v2 x v h⟩
    have same : ∀ ks : List MapEntry, (∀ x a, MapEntry.MapEntry x a ∈ ks → C x) →
        sameEntriesB (eqB O P) xs d ys d' ks = true := by
      intro ks
      induction ks with
      | nil => intro _; rfl
      | cons e ks ih =>
        obtain ⟨x, a⟩ := e
        intro h
        rw [sameEntriesB, ih fun x a m => h x a (List.mem_cons_of_mem _ m), Bool.and_true]
        exact eqB_of_veq (ihg x (h x a List.mem_cons_self) (mapGetB_in h1 m1) (mapGetB_in h2 m2))
    have e : mapEqC (eqB O P) N xs d ys d' = true := by
      rw [mapEqC, same xs hx, same ys hy, Bool.and_true, Bool.and_true]
      by_cases hc : Cov (eqB O P) N xs ys
      · rw [coverB_iff.2 hc, Bool.or_true]
      · rw [eqB_of_veq (ihd hc h1 h2), Bool.true_or]
    rw [← e]
    have cv : ∀ a, MapVal (xs ++ ys) d a ∨ MapVal (xs ++ ys) d' a → HasS O P F Rep B a := by
      rintro a ((rfl | ⟨x, hx⟩) | (rfl | ⟨x, hx⟩))
      · exact h1
      · exact (List.mem_append.1 hx).elim (v1 _ _) (v2 _ _)
      · exact h2
      · exact (List.mem_append.1 hx).elim (v1 _ _) (v2 _ _)
    refine veq_map hR (eqB O P) hN (fun x _ hx y _ hy => tot (S := A) ?_ ?_)
      fun a b ha hb => tot (S := B) (cv a ha) (cv b hb)
    · exact (List.mem_append.1 hx).elim (k1 _ _) (k2 _ _)
    · exact (List.mem_append.1 hy).elim (k1 _ _) (k2 _ _)
  | closure =>
    intro T hv _
    cases hv with | base h => simp [baseKind] at h
  | prop =>
    intro T hv _
    cases hv with | base h => simp [baseKind] at h

end

end Inox.Quotient
