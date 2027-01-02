/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Lowered.QuotientReps
public import Inox.Lowered.Distinct
public import Inox.Quotient.CapSame
import all Inox.Semantics

@[expose] public section


/-!
# A value is equal to its representative

The semantics finds a value of a kind of `repKind`, of a shape whose equivalences give Booleans, equal to
its representative (`veq_of_repV`): the chosen member of the class of a value of a quotient is equivalent
to this value, and the equivalence holds of equal representations. So the representatives of distinct
values are distinct (`dist_of_repVs`), as the typing of a set of values of quotients asks.
-/

namespace Inox.Lowered

open Inox.Semantics
open Inox.Bridge (MapVal)
open Inox.Quotient (Ev Veq Shape HasS Laws GLaws XEq EqvH BoolRep leastX choiceX_least hasX_of_hasS eqB eqB_of_veq
  veq_eqB veq_total veq_symm veq_congr_right veq_eucl cmp_shape mapGetB sameEntriesB_iff EquivOn)

/-- Two entries of maps whose keys and values the semantics finds equal. -/
def EntryEq (O : Oracle) (P : Program) (x y : MapEntry) : Prop :=
  Veq O P (entryKey x) (entryKey y) true ∧ Veq O P (entryVal x) (entryVal y) true

theorem mem_left_of_forall₂ {R : Value → Value → Prop} : ∀ {xs ys : List Value}, List.Forall₂ R xs ys →
    ∀ x ∈ xs, ∃ y ∈ ys, R x y
  | _, _, .cons h hs, x, hx => by
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨_, .head _, h⟩
    · obtain ⟨y, hy, r⟩ := mem_left_of_forall₂ hs x hx; exact ⟨y, .tail _ hy, r⟩

theorem mem_right_of_forall₂ {R : Value → Value → Prop} : ∀ {xs ys : List Value}, List.Forall₂ R xs ys →
    ∀ y ∈ ys, ∃ x ∈ xs, R x y
  | _, _, .cons h hs, y, hy => by
    rcases List.mem_cons.mp hy with rfl | hy
    · exact ⟨_, .head _, h⟩
    · obtain ⟨x, hx, r⟩ := mem_right_of_forall₂ hs y hy; exact ⟨x, .tail _ hx, r⟩

section
variable {O : Oracle} {Ps : Program} {T : Id → List Ty → Option (Id × List LK)} {Cd : Vals}
  {E : Id → Bool} {D : Id → List Ty} {σ : Id → Id} {F : Id → List Ty → Option (List Shape)}
  {Rep : Id → List Ty → Value → Prop}

/-- Two maps of equal entries, position by position, give a key the same entries. -/
theorem mapGetB_entries {k : Value} {C : Value → Prop} (hE : EquivOn C (eqB O Ps)) (hk : C k) {d d' : Value}
    (hd : Veq O Ps d d' true) : ∀ {xs ys : List MapEntry}, List.Forall₂ (EntryEq O Ps) xs ys →
      (∀ e ∈ xs, C (entryKey e)) → (∀ e ∈ ys, C (entryKey e)) →
        Veq O Ps (mapGetB (eqB O Ps) k d xs) (mapGetB (eqB O Ps) k d' ys) true
  | _, _, .nil, _, _ => hd
  | .MapEntry a b :: _, .MapEntry a' b' :: _, .cons h hs, hx, hy => by
    have e := hE.eucl a a' k (hx _ (.head _)) (hy _ (.head _)) hk (eqB_of_veq h.1)
    simp only [mapGetB, e]
    split
    · exact h.2
    · exact mapGetB_entries hE hk hd hs (fun e h => hx e (.tail _ h)) fun e h => hy e (.tail _ h)

set_option linter.unusedSectionVars false
variable (hO : O.Sound) (hQ : QuotKinds Ps T E D σ) (hS : RepKinds O Ps T Cd E D σ F Rep) (hL : GLaws O Ps Rep)
  (hB : Laws O Ps (BoolRep O Ps Rep))
  (hcongr : ∀ c f tps x y, sort_equality Ps c = some f → Rep f tps x → Rep f tps y → Veq O Ps x y true →
    EqvH O Ps f tps x y)
include hO hQ hS hL hB hcongr

mutual
/-- **The semantics finds a value equal to its representative.** -/
theorem veq_of_repV : ∀ {v w : Value} {k : LK} {S : Shape}, RepV (chosenRep O Ps F Rep) v w → repKind E k = true →
    Has T Cd k v → HasS O Ps F (BoolRep O Ps Rep) S v → HasS O Ps F (BoolRep O Ps Rep) S w → Veq O Ps v w true
  | _, _, _, _, .leaf _, _, _, h1, _ => Inox.Quotient.veq_refl hO hB h1
  | _, _, _, _, .tuple (vs := vs) hs, hk, h, h1, h2 => by
    have hT : ∃ ks, repKind E (.tuple ks) = true ∧ Has T Cd (.tuple ks) (.TupleV vs) := by
      cases h with
      | tupleNil => exact ⟨_, hk, .tupleNil⟩
      | tupleCons a b => exact ⟨_, hk, .tupleCons a b⟩
      | _ => simp [repKind] at hk
    obtain ⟨ks, hk, h⟩ := hT
    cases h1 with
    | base h1 => simp [Inox.Quotient.baseKind] at h1
    | tuple l1 h1 =>
    cases h2 with
    | tuple l2 h2 =>
    obtain ⟨N, hN⟩ := values_of_repVs hs (repKind_tuple ▸ hk) h l1 h1 l2 h2
    exact ⟨N, fun m hm => (Inox.Quotient.ve_tuple hO.toSoundRest _ _ m).trans <| by exact hN m hm⟩
  | _, _, _, _, .set (vs := vs) (ws := ws) hs, hk, h, h1, h2 => by
    cases h with
    | mset h _ _ =>
      simp only [repKind] at hk
      cases h1 with
      | base h1 => simp [Inox.Quotient.baseKind] at h1
      | @set S _ _ h1 =>
      cases h2 with
      | set h2 =>
      have hp := elems_of_repVs hs hk h h1 h2
      have hall : ∀ x ∈ vs ++ ws, HasS O Ps F (BoolRep O Ps Rep) S x := fun x hx =>
        (List.mem_append.mp hx).elim (h1 x) (h2 x)
      have key := Inox.Quotient.veq_set hO.toSoundRest (eqB O Ps) (b := ‹Ty›) (b' := ‹Ty›) (xs := vs) (ys := ws)
        fun x hx y hy => veq_eqB (veq_total hO hB (hall x hx) (hall y hy))
      have e : Inox.Quotient.setEqB (eqB O Ps) vs ws = true := by
        simp only [Inox.Quotient.setEqB, Bool.and_eq_true, List.all_eq_true, List.any_eq_true]
        refine ⟨fun x hx => ?_, fun y hy => ?_⟩
        · obtain ⟨y, hy, e⟩ := mem_left_of_forall₂ hp x hx
          exact ⟨y, hy, eqB_of_veq (veq_symm hO hB (h1 x hx) (h2 y hy) e)⟩
        · obtain ⟨x, hx, e⟩ := mem_right_of_forall₂ hp y hy
          exact ⟨x, hx, eqB_of_veq e⟩
      rwa [e] at key
    | _ => simp [repKind] at hk
  | _, _, _, _, .map (A := A) (B := B) (xs := xs) (ys := ys) (d := d) (e := d') hs hd, hk, h, h1, h2 => by
    cases h with
    | mmap hh hw hdh hA hB' hn =>
      simp only [repKind, Bool.and_eq_true] at hk
      cases h1 with
      | base h1 => simp [Inox.Quotient.baseKind] at h1
      | @map kt K W _ _ _ _ k1 w1 d1 n1 c1 t1 =>
      cases h2 with
      | map k2 w2 d2 n2 c2 t2 =>
      have hp := entries_of_repVE hs hk.1.1 hk.1.2 hh hw k1 w1 k2 w2
      have hdv := veq_of_repV hd hk.1.2 hdh d1 d2
      have hE := (cmp_shape (F := F) hO hB K).equiv
      have hkey : ∀ x v, MapEntry.MapEntry x v ∈ xs ++ ys → HasS O Ps F (BoolRep O Ps Rep) K x := fun x v hx =>
        (List.mem_append.mp hx).elim (k1 x v) (k2 x v)
      have hval : ∀ a, MapVal (xs ++ ys) d a ∨ MapVal (xs ++ ys) d' a → HasS O Ps F (BoolRep O Ps Rep) W a := by
        rintro a ((rfl | ⟨x, hx⟩) | (rfl | ⟨x, hx⟩))
        · exact d1
        · exact (List.mem_append.mp hx).elim (w1 x a) (w2 x a)
        · exact d2
        · exact (List.mem_append.mp hx).elim (w1 x a) (w2 x a)
      have key := Inox.Quotient.veq_map hO.toSoundRest (eqB O Ps) (vt := B) (kt' := A) (vt' := B) n1
        (fun x v hx y w hy => veq_eqB (veq_total hO hB (hkey x v hx) (hkey y w hy)))
        fun a b ha hb => veq_eqB (veq_total hO hB (hval a ha) (hval b hb))
      have e : Inox.Quotient.mapEqC (eqB O Ps) (Inox.Quotient.progKeyN Ps kt) xs d ys d' = true := by
        simp only [Inox.Quotient.mapEqC, eqB_of_veq hdv, Bool.true_or, Bool.true_and, Bool.and_eq_true,
          sameEntriesB_iff]
        have get : ∀ k, HasS O Ps F (BoolRep O Ps Rep) K k →
            eqB O Ps (mapGetB (eqB O Ps) k d xs) (mapGetB (eqB O Ps) k d' ys) = true := fun k hk =>
          eqB_of_veq (mapGetB_entries hE hk hdv hp (fun ⟨a, b⟩ h => k1 a b h) fun ⟨a, b⟩ h => k2 a b h)
        exact ⟨fun k w h => get k (k1 k w h), fun k w h => get k (k2 k w h)⟩
      rwa [e] at key
    | _ => simp [repKind] at hk
  | _, _, _, _, .adt (c := c) (tps := tps) (vs := vs) hs, hk, h, h1, h2 => by
    have hH := h
    have ihf := fun (ks : List LK) (ss : List Shape) => values_of_repVs (ks := ks) (ss := ss) hs
    cases h with
    | @data s _ _ ks _ hc h hd =>
      have hks := (hQ.eqOk _ _ _ _ hc hk).1
      cases he : sort_equality Ps c with
      | none =>
        cases h1 with
        | base h1 => simp [Inox.Quotient.baseKind] at h1
        | quot _ k2 => rw [he] at k2; cases k2
        | adt _ _ f1 l1 h1 =>
        cases h2 with
        | quot _ k2 => rw [he] at k2; cases k2
        | adt _ _ f2 l2 h2 =>
        cases f1.symm.trans f2
        have e0 := chosenRep_own (O := O) (F := F) (Rep := Rep) he tps vs
        obtain ⟨N, hN⟩ := ihf _ _ hks (by rw [e0]; exact h) (by rw [e0]; exact l1)
          (by rw [e0]; exact h1) l2 h2
        rw [e0] at hN
        exact ⟨N, fun m hm => by dsimp only; rw [Inox.Quotient.ve_adt_none hO.toSoundRest he, ite_eq_left rfl]; exact hN m hm⟩
      | some f =>
        obtain ⟨k, rfl⟩ := List.length_eq_one_iff.mp (hQ.one he hc)
        cases h1 with
        | base h1 => simp [Inox.Quotient.baseKind] at h1
        | adt _ k2 => rw [he] at k2; cases k2
        | @quot _ _ _ _ x r1 k1 h1 =>
        cases k1.symm.trans he
        have hX := Inox.Quotient.hasX_of_hasS (F := F) (.quot r1 k1 h1)
        obtain ⟨m1, m2⟩ := (choiceX_least hO hL).mem _ _ _ hX
        obtain ⟨y, e1, e2, -, -⟩ := chosen_spec hO hQ hS hL hk he hH
        rw [e1] at m1 m2
        have ry : Rep f tps y := by
          cases m1 with
          | adt _ k2 => rw [he] at k2; cases k2
          | quot _ k2 k3 => cases k2.symm.trans he; exact k3
        cases h2 with
        | adt _ k2 => rw [he] at k2; cases k2
        | @quot _ _ _ _ y0 r2 k2 h2 =>
        cases k2.symm.trans he
        have exy : EqvH O Ps f tps x y := by
          cases m2 with
          | base h => simp [Inox.Quotient.baseKind] at h
          | adt k2 => rw [he] at k2; cases k2
          | quot k2 k3 => cases k2.symm.trans he; exact k3
        have hy : Has T Cd (.tuple [k]) (.TupleV [y]) := by
          cases hS.mem he hc hk ry with
          | data hc' h' _ => rw [hc] at hc'; cases hc'; exact h'
        have b1 := hS.repB he hc hk ry
        have b2 := hS.repB he hc hk h2.1
        obtain ⟨N, hN⟩ := ihf _ [kShape σ D k] hks (by rw [e2]; exact hy) (by rw [e2]; rfl)
          (by rw [e2]; intro p hp; cases List.mem_singleton.mp hp; exact b1) rfl
          (by intro p hp; cases List.mem_singleton.mp hp; exact b2)
        rw [e2] at hN
        have eyy := hcongr c f tps y y0 he ry h2.1
          (Inox.Quotient.veq_tuple_at hO ⟨N, hN N (Int.le_refl _)⟩ |>.2 (y, y0) (.head _))
        have exy0 := hL.trans c f tps x y y0 he h1.1 ry h2.1 exy eyy
        obtain ⟨n, b, hn⟩ := hB.total c f tps x y0 he h1 h2
        have : b = true := by
          rcases exy0 with ⟨m, hm⟩ | ⟨m, t, env, hm, -⟩
          · cases Inox.Quotient.call_ok_det hO hn hm; rfl
          · cases Inox.Quotient.call_ok_det hO hn hm
        subst this
        exact (Inox.Quotient.veq_quot_true hO he).2 ⟨n, hn⟩
    | _ => simp [repKind] at hk
/-- `veq_of_repV` of each component of a tuple. -/
theorem values_of_repVs : ∀ {vs ws : List Value} {ks : List LK} {ss : List Shape},
    RepVs (chosenRep O Ps F Rep) vs ws → ks.all (repKind E) = true → Has T Cd (.tuple ks) (.TupleV vs) →
      vs.length = ss.length → (∀ p ∈ vs.zip ss, HasS O Ps F (BoolRep O Ps Rep) p.2 p.1) →
      ws.length = ss.length → (∀ p ∈ ws.zip ss, HasS O Ps F (BoolRep O Ps Rep) p.2 p.1) →
        Ev (fun n => O.values_eq Ps n vs ws) true
  | _, _, _, _, .nil, _, _, _, _, _, _ => ⟨0, fun m _ => by dsimp only; rw [hO.values_eq]⟩
  | _, _, k :: ks, S :: ss, .cons hv hs, hk, .tupleCons ha hr, l1, h1, l2, h2 => by
    simp only [List.all_cons, Bool.and_eq_true] at hk
    obtain ⟨N, hN⟩ := veq_of_repV hv hk.1 ha (h1 _ (.head _)) (h2 _ (.head _))
    obtain ⟨N', hN'⟩ := values_of_repVs hs hk.2 hr (by simpa using l1) (fun p hp => h1 p (.tail _ hp))
      (by simpa using l2) fun p hp => h2 p (.tail _ hp)
    refine ⟨max N N', fun m hm => ?_⟩
    dsimp only
    rw [hO.values_eq]
    simp only [hN m (Int.le_trans (Int.le_max_left _ _) hm), hN' m (Int.le_trans (Int.le_max_right _ _) hm)]
    simp
/-- `veq_of_repV` of each element of a set. -/
theorem elems_of_repVs : ∀ {vs ws : List Value} {k : LK} {S : Shape},
    RepVs (chosenRep O Ps F Rep) vs ws → repKind E k = true → (∀ v ∈ vs, Has T Cd k v) →
      (∀ v ∈ vs, HasS O Ps F (BoolRep O Ps Rep) S v) → (∀ w ∈ ws, HasS O Ps F (BoolRep O Ps Rep) S w) →
        List.Forall₂ (fun v w => Veq O Ps v w true) vs ws
  | _, _, _, _, .nil, _, _, _, _ => .nil
  | _, _, _, _, .cons hv hs, hk, h, h1, h2 =>
    .cons (veq_of_repV hv hk (h _ (.head _)) (h1 _ (.head _)) (h2 _ (.head _)))
      (elems_of_repVs hs hk (fun v m => h v (.tail _ m)) (fun v m => h1 v (.tail _ m)) fun v m => h2 v (.tail _ m))
/-- `veq_of_repV` of each entry of a map. -/
theorem entries_of_repVE : ∀ {xs ys : List MapEntry} {k u : LK} {K W : Shape},
    RepVE (chosenRep O Ps F Rep) xs ys → repKind E k = true → repKind E u = true →
      (∀ a b, MapEntry.MapEntry a b ∈ xs → Has T Cd k a) → (∀ a b, MapEntry.MapEntry a b ∈ xs → Has T Cd u b) →
      (∀ a b, MapEntry.MapEntry a b ∈ xs → HasS O Ps F (BoolRep O Ps Rep) K a) →
      (∀ a b, MapEntry.MapEntry a b ∈ xs → HasS O Ps F (BoolRep O Ps Rep) W b) →
      (∀ a b, MapEntry.MapEntry a b ∈ ys → HasS O Ps F (BoolRep O Ps Rep) K a) →
      (∀ a b, MapEntry.MapEntry a b ∈ ys → HasS O Ps F (BoolRep O Ps Rep) W b) →
        List.Forall₂ (EntryEq O Ps) xs ys
  | _, _, _, _, _, _, .nil, _, _, _, _, _, _, _, _ => .nil
  | _, _, _, _, _, _, .cons ha hb hs, hk, hu, h, g, h1, g1, h2, g2 =>
    .cons ⟨veq_of_repV ha hk (h _ _ (.head _)) (h1 _ _ (.head _)) (h2 _ _ (.head _)),
        veq_of_repV hb hu (g _ _ (.head _)) (g1 _ _ (.head _)) (g2 _ _ (.head _))⟩
      (entries_of_repVE hs hk hu (fun a b m => h a b (.tail _ m)) (fun a b m => g a b (.tail _ m))
        (fun a b m => h1 a b (.tail _ m)) (fun a b m => g1 a b (.tail _ m)) (fun a b m => h2 a b (.tail _ m))
        fun a b m => g2 a b (.tail _ m))
end

omit hQ hS hL hcongr in
/-- Values that are equal to distinct ones, position by position, are distinct. -/
theorem dist_of_veqs {S : Shape} : ∀ {vs ws : List Value}, List.Forall₂ (fun v w => Veq O Ps v w true) vs ws →
    (∀ v ∈ vs, HasS O Ps F (BoolRep O Ps Rep) S v ∧ contains_function v = false) →
    (∀ w ∈ ws, HasS O Ps F (BoolRep O Ps Rep) S w) → Dist O Ps vs → Dist O Ps ws
  | _, _, .nil, _, _, h => h
  | x :: vs, y :: ws, .cons h hs, h1, h2, hd => by
    obtain ⟨d1, d2⟩ := (dist_cons hO).mp hd
    refine (dist_cons hO).mpr ⟨fun _ b hb _ => ?_, dist_of_veqs hs (fun v m => h1 v (.tail _ m))
      (fun w m => h2 w (.tail _ m)) d2⟩
    obtain ⟨a, ha, e⟩ := mem_right_of_forall₂ hs b hb
    have sa := h1 a (.tail _ ha)
    have sx := h1 x (.head _)
    have sb := h2 b (.tail _ hb)
    have h0 := (Inox.Quotient.veq_iff hO).mpr (d1 sx.2 a ha sa.2)
    exact (Inox.Quotient.veq_iff hO).mp (veq_congr_right hO hB sx.1 (h2 y (.head _)) sb h
      (veq_eucl hO hB sa.1 sb sx.1 e h0))

/-- **The representatives of distinct values are distinct.** -/
theorem dist_of_repVs {vs ws : List Value} {k : LK} {S : Shape} (hr : RepVs (chosenRep O Ps F Rep) vs ws)
    (hk : repKind E k = true) (hv : ∀ v ∈ vs, Has T Cd k v)
    (h1 : ∀ v ∈ vs, HasS O Ps F (BoolRep O Ps Rep) S v ∧ contains_function v = false)
    (h2 : ∀ w ∈ ws, HasS O Ps F (BoolRep O Ps Rep) S w) (hd : Dist O Ps vs) : Dist O Ps ws :=
  dist_of_veqs hO hB (elems_of_repVs hO hQ hS hL hB hcongr hr hk hv (fun v m => (h1 v m).1) h2) h1 h2 hd

end

end Inox.Lowered
