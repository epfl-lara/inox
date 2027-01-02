/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Quotient.Laws
public import Inox.Founded
import all Inox.Semantics

@[expose] public section


/-!
# The equality of values whose quotients may have equivalences that are propositions

`value_eq` compares the values of a quotient by calling its equivalence, and is stuck where the call
gives a proposition. The source compares the values of a type that holds such a quotient with
`ExtEquals` instead (`Inox/PropRead.lean`), whose intended truth is `ext_equal`: on a quotient, the
equivalence holds, as `true` or as a proposition that holds (`EqvH`).

`XEq O P a b` is that equality on the values of shapes (`HasX`): data are equal, tuples and the values
of sorts without an equivalence are equal position by position, sets are each other's subsets, and two
values of a quotient are equal when its equivalence holds of their representations. `ext_equal`
compares bags and maps by `value_eq`, so their elements and keys have shapes of `HasS`, on the
representations whose equivalences give Booleans (`BoolRep`), and `XEq` compares them by `Veq`.

Under the general laws (`GLaws`), `XEq` is an equivalence on the values of each shape (`xeq_refl`,
`xeq_symm`, `xeq_trans`).
-/

namespace Inox.Quotient
open Inox.Semantics Inox.Bridge

section
variable (O : Oracle) (P : Program) (F : Id → List Ty → Option (List Shape))
  (Rep : Id → List Ty → Value → Prop)

/-- The value has the shape, where the representations of quotients are of `Rep`: like `HasS`, but bags
and maps have shapes of `HasS` on the representations whose equivalences give Booleans. -/
inductive HasX : Shape → Value → Prop where
  | base {k : Kind} {v : Value} : baseKind v = some k → inRange v = true → HasX (.base k) v
  | tuple {ss : List Shape} {xs : List Value} : xs.length = ss.length →
      (∀ p ∈ xs.zip ss, HasX p.2 p.1) → HasX (.tuple ss) (.TupleV xs)
  | set {s : Shape} {b : Ty} {xs : List Value} : (∀ x ∈ xs, HasX s x) → HasX (.set s) (.SetV b xs)
  | bag {s : Shape} {v : Value} : HasS O P F (BoolRep O P Rep) (.bag s) v → HasX (.bag s) v
  | map {kt : Ty} {k w : Shape} {v : Value} : HasS O P F (BoolRep O P Rep) (.map kt k w) v →
      HasX (.map kt k w) v
  | adt {s c : Id} {tps : List Ty} {ss : List Shape} {vs : List Value} : ctorSort P c = some s →
      sort_equality P c = none → F c tps = some ss → vs.length = ss.length →
      (∀ p ∈ vs.zip ss, HasX p.2 p.1) → HasX (.adt s tps) (.ADTV c tps vs)
  | quot {s c f : Id} {tps : List Ty} {x : Value} : ctorSort P c = some s →
      sort_equality P c = some f → Rep f tps x → HasX (.adt s tps) (.ADTV c tps [x])

/-- The equality of values that `ext_equal` gives: data equal, tuples, sets and values of sorts without
an equivalence by their elements, values of quotients by the equivalence, bags and maps by
`value_eq`. -/
inductive XEq : Value → Value → Prop where
  | base {a : Value} {k : Kind} : baseKind a = some k → XEq a a
  | tuple {xs ys : List Value} : xs.length = ys.length → (∀ p ∈ xs.zip ys, XEq p.1 p.2) →
      XEq (.TupleV xs) (.TupleV ys)
  | adt {c : Id} {tps tps' : List Ty} {xs ys : List Value} : sort_equality P c = none →
      xs.length = ys.length → (∀ p ∈ xs.zip ys, XEq p.1 p.2) → XEq (.ADTV c tps xs) (.ADTV c tps' ys)
  | quot {c d f : Id} {tps tps' : List Ty} {x y : Value} : sort_equality P c = some f →
      EqvH O P f tps x y → XEq (.ADTV c tps [x]) (.ADTV d tps' [y])
  | set {b b' : Ty} {xs ys : List Value} (R : Value → Value → Prop) : (∀ x y, R x y → XEq x y) →
      (∀ x ∈ xs, ∃ y ∈ ys, R x y) → (∀ y ∈ ys, ∃ x ∈ xs, R x y) → XEq (.SetV b xs) (.SetV b' ys)
  | bag {b b' : Ty} {xs ys : List BagEntry} : Veq O P (.BagV b xs) (.BagV b' ys) true →
      XEq (.BagV b xs) (.BagV b' ys)
  | map {kt vt kt' vt' : Ty} {xs ys : List MapEntry} {d d' : Value} :
      Veq O P (.MapV kt vt xs d) (.MapV kt' vt' ys d') true → XEq (.MapV kt vt xs d) (.MapV kt' vt' ys d')

end

variable {O : Oracle} {P : Program} {F : Id → List Ty → Option (List Shape)}
  {Rep : Id → List Ty → Value → Prop}

/-- The positions of two lists of the same length as a list of shapes. -/
theorem zip_shapes {xs ys : List Value} {ss : List Shape} (hx : xs.length = ss.length)
    (hy : ys.length = ss.length) {p : Value × Value} (hp : p ∈ xs.zip ys) :
    ∃ s, (p.1, s) ∈ xs.zip ss ∧ (p.2, s) ∈ ys.zip ss := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
  have hix : i < xs.length := by simp at hi; omega
  have hiy : i < ys.length := by simp at hi; omega
  have his : i < ss.length := by omega
  refine ⟨ss[i], ?_, ?_⟩
  · have := List.getElem_mem (l := xs.zip ss) (n := i) (by simp; omega)
    simpa [List.getElem_zip] using this
  · have := List.getElem_mem (l := ys.zip ss) (n := i) (by simp; omega)
    simpa [List.getElem_zip] using this

theorem zip_self_mem {xs : List Value} {x : Value} (h : x ∈ xs) : (x, x) ∈ xs.zip xs := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem h
  have := List.getElem_mem (l := xs.zip xs) (n := i) (by simp; omega)
  simpa [List.getElem_zip] using this

theorem zip_idx {α β : Type} {xs : List α} {ys : List β} {R : α → β → Prop} :
    (∀ p ∈ xs.zip ys, R p.1 p.2) ↔ ∀ i (h1 : i < xs.length) (h2 : i < ys.length), R xs[i] ys[i] := by
  constructor
  · intro h i h1 h2
    have hm : (xs[i], ys[i]) ∈ xs.zip ys := by
      have := List.getElem_mem (l := xs.zip ys) (n := i) (by simp; omega)
      simpa [List.getElem_zip] using this
    exact h _ hm
  · intro h p hp
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
    simp only [List.getElem_zip]
    exact h i (by simp at hi; omega) (by simp at hi; omega)

theorem zip_get_mem {α β : Type} {xs : List α} {ys : List β} (i : Nat) (h1 : i < xs.length)
    (h2 : i < ys.length) : (xs[i], ys[i]) ∈ xs.zip ys := by
  have := List.getElem_mem (l := xs.zip ys) (n := i) (by simp; omega)
  simpa [List.getElem_zip] using this

theorem ctorSort_of_hasX {s c : Id} {tps tps' : List Ty} {vs : List Value}
    (h : HasX O P F Rep (.adt s tps) (.ADTV c tps' vs)) : ctorSort P c = some s ∧ tps' = tps := by
  cases h with
  | adt h1 => exact ⟨h1, rfl⟩
  | quot h1 => exact ⟨h1, rfl⟩

section Laws
variable (hO : O.Sound) (hL : GLaws O P Rep)
include hO hL

/-- `XEq` is reflexive on the values of a shape. -/
theorem xeq_refl {T : Shape} {a : Value} (ha : HasX O P F Rep T a) : XEq O P a a := by
  induction ha with
  | base h _ => exact .base h
  | tuple _ _ ih =>
    rename_i ss xs hl _
    exact .tuple rfl fun p hp => by
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
      have hi' : i < xs.length := by simp at hi; omega
      have hm : (xs[i], ss[i]'(by omega)) ∈ xs.zip ss := by
        have := List.getElem_mem (l := xs.zip ss) (n := i) (by simp; omega)
        simpa [List.getElem_zip] using this
      simpa [List.getElem_zip] using ih _ hm
  | set _ ih =>
    exact .set (fun x y => x = y ∧ XEq O P x x) (fun _ _ h => h.1 ▸ h.2)
      (fun x hx => ⟨x, hx, rfl, ih x hx⟩) (fun x hx => ⟨x, hx, rfl, ih x hx⟩)
  | bag h =>
    cases h with
    | bag _ _ => exact .bag (veq_refl hO hL.bool (.bag ‹_› ‹_›))
  | map h =>
    cases h with
    | map _ _ _ _ _ _ => exact .map (veq_refl hO hL.bool (.map ‹_› ‹_› ‹_› ‹_› ‹_› ‹_›))
  | adt _ hc _ _ _ ih =>
    rename_i ss vs _ _ _ _
    exact .adt hc rfl fun p hp => by
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
      have hi' : i < vs.length := by simp at hi; omega
      have hm : (vs[i], ss[i]'(by omega)) ∈ vs.zip ss := by
        have := List.getElem_mem (l := vs.zip ss) (n := i) (by simp; omega)
        simpa [List.getElem_zip] using this
      simpa [List.getElem_zip] using ih _ hm
  | quot _ hc hx => exact .quot hc (hL.refl _ _ _ _ hc hx)

/-- `XEq` is symmetric on the values of a shape. -/
theorem xeq_symm {T : Shape} {a b : Value} (ha : HasX O P F Rep T a) (hb : HasX O P F Rep T b)
    (h : XEq O P a b) : XEq O P b a := by
  induction ha generalizing b with
  | base hk =>
    cases h with
    | base h' => exact .base h'
    | _ => simp [baseKind] at hk
  | @tuple ss xs hl _ ih =>
    cases hb with
    | @tuple _ ys hl' hys =>
      cases h with
      | tuple hlen hxy =>
        refine (zip_idx (R := XEq O P)).2 (fun i h1 h2 => ?_) |> .tuple hlen.symm
        exact ih _ (zip_get_mem i h2 (by omega)) (hys _ (zip_get_mem i h1 (by omega)))
          (hxy _ (zip_get_mem i h2 h1))
      | base hk => simp [baseKind] at hk
  | @set S B xs _ ih =>
    cases hb with
    | @set _ B' ys hys =>
      cases h with
      | set R hR h1 h2 =>
        refine .set (fun x y => x ∈ ys ∧ y ∈ xs ∧ R y x) (fun x y ⟨hx, hy, hr⟩ => ih y hy (hys x hx) (hR _ _ hr))
          (fun y hy => ?_) (fun x hx => ?_)
        · obtain ⟨x, hx, hr⟩ := h2 y hy; exact ⟨x, hx, hy, hx, hr⟩
        · obtain ⟨y, hy, hr⟩ := h1 x hx; exact ⟨y, hy, hy, hx, hr⟩
      | base hk => simp [baseKind] at hk
  | bag h0 =>
    cases h0 with
    | bag h3 h4 =>
      cases h with
      | bag e =>
        cases hb with
        | bag hb' => exact .bag (veq_symm hO hL.bool (.bag h3 h4) hb' e)
      | base hk => simp [baseKind] at hk
  | map h0 =>
    cases h0 with
    | map h3 h4 h5 h6 h7 h8 =>
      cases h with
      | map e =>
        cases hb with
        | map hb' => exact .map (veq_symm hO hL.bool (.map h3 h4 h5 h6 h7 h8) hb' e)
      | base hk => simp [baseKind] at hk
  | @adt s c tps ss vs hs hc hF hl _ ih =>
    cases h with
    | @adt _ _ _ _ ys _ hlen hxy =>
      cases hb with
      | adt _ _ hF' hl' hys =>
        rw [hF] at hF'; cases hF'
        refine (zip_idx (R := XEq O P)).2 (fun i h1 h2 => ?_) |> .adt hc hlen.symm
        exact ih _ (zip_get_mem i h2 (by omega)) (hys _ (zip_get_mem i h1 (by omega)))
          (hxy _ (zip_get_mem i h2 h1))
      | quot hs' hc' => rw [sort_equality_same hs hs'] at hc; rw [hc] at hc'; cases hc'
    | quot hc' => rw [hc] at hc'; cases hc'
    | base hk => simp [baseKind] at hk
  | quot hs hc hx =>
    cases h with
    | quot hc' e =>
      rw [hc] at hc'; cases hc'
      cases hb with
      | quot hs' hc'' hy =>
        rw [← sort_equality_same hs hs', hc] at hc''; cases hc''
        exact .quot (by rw [← sort_equality_same hs hs']; exact hc) (hL.symm _ _ _ _ _ hc hx hy e)
      | adt hs' hc'' => rw [← sort_equality_same hs hs', hc] at hc''; cases hc''
    | adt hc' => rw [hc] at hc'; cases hc'
    | base hk => simp [baseKind] at hk

/-- `XEq` is transitive on the values of a shape. -/
theorem xeq_trans {T : Shape} {a b c : Value} (ha : HasX O P F Rep T a) (hb : HasX O P F Rep T b)
    (hc : HasX O P F Rep T c) (h : XEq O P a b) (h' : XEq O P b c) : XEq O P a c := by
  induction ha generalizing b c with
  | base hk =>
    cases h with
    | base _ => exact h'
    | _ => simp [baseKind] at hk
  | @tuple ss xs hl _ ih =>
    cases hb with
    | @tuple _ ys hl' hys =>
      cases hc with
      | @tuple _ zs hl'' hzs =>
        cases h with
        | tuple hlen hxy =>
          cases h' with
          | tuple hlen' hyz =>
            refine (zip_idx (R := XEq O P)).2 (fun i h1 h2 => ?_) |> .tuple (hlen.trans hlen')
            have hiy : i < ys.length := by omega
            have his : i < ss.length := by omega
            exact ih (xs[i], ss[i]) (zip_get_mem i h1 his) (hys (ys[i], ss[i]) (zip_get_mem i hiy his))
              (hzs (zs[i], ss[i]) (zip_get_mem i h2 his)) (hxy (xs[i], ys[i]) (zip_get_mem i h1 hiy))
              (hyz (ys[i], zs[i]) (zip_get_mem i hiy h2))
          | base hk => simp [baseKind] at hk
        | base hk => simp [baseKind] at hk
  | @set S B xs _ ih =>
    cases hb with
    | @set _ B' ys hys =>
      cases hc with
      | @set _ B'' zs hzs =>
        cases h with
        | set R hR h1 h2 =>
          cases h' with
          | set R' hR' h1' h2' =>
            refine .set (fun x z => x ∈ xs ∧ z ∈ zs ∧ ∃ y ∈ ys, R x y ∧ R' y z)
              (fun x z ⟨hx, hz, y, hy, r, r'⟩ => ih x hx (hys y hy) (hzs z hz) (hR _ _ r) (hR' _ _ r'))
              (fun x hx => ?_) (fun z hz => ?_)
            · obtain ⟨y, hy, r⟩ := h1 x hx
              obtain ⟨z, hz, r'⟩ := h1' y hy
              exact ⟨z, hz, hx, hz, y, hy, r, r'⟩
            · obtain ⟨y, hy, r'⟩ := h2' z hz
              obtain ⟨x, hx, r⟩ := h2 y hy
              exact ⟨x, hx, hx, hz, y, hy, r, r'⟩
          | base hk => simp [baseKind] at hk
        | base hk => simp [baseKind] at hk
  | bag h0 =>
    cases h0 with
    | bag h3 h4 =>
      cases h with
      | bag e =>
        cases h' with
        | bag e' =>
          cases hb with
          | bag hb' =>
            cases hc with
            | bag hc' => exact .bag (veq_trans hO hL.bool (.bag h3 h4) hb' hc' e e')
        | base hk => simp [baseKind] at hk
      | base hk => simp [baseKind] at hk
  | map h0 =>
    cases h0 with
    | map h3 h4 h5 h6 h7 h8 =>
      cases h with
      | map e =>
        cases h' with
        | map e' =>
          cases hb with
          | map hb' =>
            cases hc with
            | map hc' => exact .map (veq_trans hO hL.bool (.map h3 h4 h5 h6 h7 h8) hb' hc' e e')
        | base hk => simp [baseKind] at hk
      | base hk => simp [baseKind] at hk
  | @adt s c tps ss vs hs hcn hF hl _ ih =>
    cases h with
    | @adt _ _ _ _ ys _ hlen hxy =>
      cases hb with
      | adt _ _ hF' hl' hys =>
        rw [hF] at hF'; cases hF'
        cases h' with
        | @adt _ _ _ _ zs _ hlen' hyz =>
          cases hc with
          | adt _ _ hF'' hl'' hzs =>
            rw [hF] at hF''; cases hF''
            refine (zip_idx (R := XEq O P)).2 (fun i h1 h2 => ?_) |> .adt hcn (hlen.trans hlen')
            have hiy : i < ys.length := by omega
            have his : i < ss.length := by omega
            exact ih (vs[i], ss[i]) (zip_get_mem i h1 his) (hys (ys[i], ss[i]) (zip_get_mem i hiy his))
              (hzs (zs[i], ss[i]) (zip_get_mem i h2 his)) (hxy (vs[i], ys[i]) (zip_get_mem i h1 hiy))
              (hyz (ys[i], zs[i]) (zip_get_mem i hiy h2))
          | quot hs' hc' => rw [sort_equality_same hs hs'] at hcn; rw [hcn] at hc'; cases hc'
        | quot hc' => rw [hcn] at hc'; cases hc'
        | base hk => simp [baseKind] at hk
      | quot hs' hc' => rw [sort_equality_same hs hs'] at hcn; rw [hcn] at hc'; cases hc'
    | quot hc' => rw [hcn] at hc'; cases hc'
    | base hk => simp [baseKind] at hk
  | quot hs hcf hx =>
    cases h with
    | quot hc' e =>
      rw [hcf] at hc'; cases hc'
      cases hb with
      | quot hs' hc'' hy =>
        rw [← sort_equality_same hs hs', hcf] at hc''; cases hc''
        cases h' with
        | quot hc3 e' =>
          rw [← sort_equality_same hs hs', hcf] at hc3; cases hc3
          cases hc with
          | quot hs'' hc4 hz =>
            rw [← sort_equality_same hs hs'', hcf] at hc4; cases hc4
            exact .quot hcf (hL.trans _ _ _ _ _ _ hcf hx hy hz e e')
          | adt hs'' hc4 => rw [← sort_equality_same hs hs'', hcf] at hc4; cases hc4
        | adt hc3 => rw [← sort_equality_same hs hs', hcf] at hc3; cases hc3
        | base hk => simp [baseKind] at hk
      | adt hs' hc'' => rw [← sort_equality_same hs hs', hcf] at hc''; cases hc''
    | adt hc' => rw [hcf] at hc'; cases hc'
    | base hk => simp [baseKind] at hk

end Laws

/-! ## On the shapes whose equivalences give Booleans, `XEq` is `Veq true` -/

/-- A value of a shape, whose equivalences give Booleans, has the shape of `HasX`. -/
theorem hasX_of_hasS {T : Shape} {a : Value} (h : HasS O P F (BoolRep O P Rep) T a) :
    HasX O P F Rep T a := by
  induction h with
  | base h hr_ => exact .base h hr_
  | tuple hl _ ih => exact .tuple hl ih
  | set _ ih => exact .set ih
  | bag h1 h2 => exact .bag (.bag h1 h2)
  | map h1 h2 h3 h4 h5 h6 => exact .map (.map h1 h2 h3 h4 h5 h6)
  | adt h1 h2 h3 h4 _ ih => exact .adt h1 h2 h3 h4 ih
  | quot h1 h2 h3 => exact .quot h1 h2 h3.1

section Bridge
variable (hO : O.Sound) (hL : GLaws O P Rep)
include hO hL

open Classical in
theorem veq_true_iff_eqB {a b : Value} {T : Shape} (ha : HasS O P F (BoolRep O P Rep) T a)
    (hb : HasS O P F (BoolRep O P Rep) T b) : Veq O P a b true ↔ eqB O P a b = true := by
  constructor
  · exact eqB_of_veq
  · intro h; have := veq_eqB (veq_total hO hL.bool ha hb); rwa [h] at this

/-- Lists of values compared position by position, with enough fuel. -/
theorem veq_list_true {xs ys : List Value} (hl : xs.length = ys.length)
    (hp : ∀ p ∈ xs.zip ys, ∃ T, HasS O P F (BoolRep O P Rep) T p.1 ∧ HasS O P F (BoolRep O P Rep) T p.2) :
    Ev (fun n => O.values_eq P n xs ys) true ↔ ∀ p ∈ xs.zip ys, Veq O P p.1 p.2 true := by
  have E := ev_values_eq hO.toSoundRest (eqB O P) hl fun p hp' => by
    obtain ⟨T, h1, h2⟩ := hp p hp'
    exact veq_eqB (veq_total hO hL.bool h1 h2)
  constructor
  · intro h p hp'
    have e := Ev.unique h E
    obtain ⟨T, h1, h2⟩ := hp p hp'
    exact (veq_true_iff_eqB hO hL h1 h2).2 (List.all_eq_true.1 e.symm p hp')
  · intro h
    have e : ((xs.zip ys).all fun p => eqB O P p.1 p.2) = true := List.all_eq_true.2 fun p hp' => by
      obtain ⟨T, h1, h2⟩ := hp p hp'
      exact (veq_true_iff_eqB hO hL h1 h2).1 (h p hp')
    rwa [e] at E

open Classical in
/-- On the values of shapes whose equivalences give Booleans, `XEq` is `Veq true`. -/
theorem xeq_iff_veq {T : Shape} {a b : Value} (ha : HasS O P F (BoolRep O P Rep) T a)
    (hb : HasS O P F (BoolRep O P Rep) T b) : XEq O P a b ↔ Veq O P a b true := by
  induction ha generalizing b with
  | @base k a hk hr =>
    cases hb with
    | base hk' hr' =>
      rename_i b
      have E : Veq O P a b (decide (a = b)) := ev_const fun m => ve_base hO.toSoundRest hk hk' m
      constructor
      · intro h
        cases h with
        | base _ => simpa using E
        | _ => simp [baseKind] at hk
      · intro h
        have e := veq_unique h E
        have : a = b := by simpa using e.symm
        subst this; exact .base hk
  | @tuple ss xs hl hxs ih =>
    cases hb with
    | @tuple _ ys hl' hys =>
      have hp : ∀ p ∈ xs.zip ys, ∃ T, HasS O P F (BoolRep O P Rep) T p.1 ∧
          HasS O P F (BoolRep O P Rep) T p.2 := fun p hp => by
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
        simp only [List.length_zip] at hi
        simp only [List.getElem_zip]
        exact ⟨ss[i]'(by omega), hxs _ (zip_get_mem i (by omega) (by omega)),
          hys _ (zip_get_mem i (by omega) (by omega))⟩
      have hv : Veq O P (.TupleV xs) (.TupleV ys) true ↔ Ev (fun n => O.values_eq P n xs ys) true := by
        unfold Veq; rw [show (fun n => O.value_eq P n (.TupleV xs) (.TupleV ys)) =
          fun n => O.values_eq P n xs ys from funext (ve_tuple hO.toSoundRest xs ys)]
      rw [hv, veq_list_true hO hL (hl.trans hl'.symm) hp]
      constructor
      · intro h
        cases h with
        | tuple _ hxy =>
          intro p hp'
          obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp'
          simp only [List.length_zip] at hi
          simp only [List.getElem_zip]
          exact (ih (xs[i], ss[i]'(by omega)) (zip_get_mem i (by omega) (by omega))
            (hys (ys[i], ss[i]'(by omega)) (zip_get_mem i (by omega) (by omega)))).1
            (hxy (xs[i], ys[i]) (zip_get_mem i (by omega) (by omega)))
        | base hk => simp [baseKind] at hk
      · intro h
        refine .tuple (hl.trans hl'.symm) fun p hp' => ?_
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp'
        simp only [List.length_zip] at hi
        simp only [List.getElem_zip]
        exact (ih (xs[i], ss[i]'(by omega)) (zip_get_mem i (by omega) (by omega))
          (hys (ys[i], ss[i]'(by omega)) (zip_get_mem i (by omega) (by omega)))).2
          (h (xs[i], ys[i]) (zip_get_mem i (by omega) (by omega)))
  | @set S B xs hxs ih =>
    cases hb with
    | @set _ B' ys hys =>
      have hall : ∀ x ∈ xs ++ ys, HasS O P F (BoolRep O P Rep) S x := fun x hx =>
        (List.mem_append.1 hx).elim (hxs x) (hys x)
      have E := veq_set hO.toSoundRest (eqB O P) (b := B) (b' := B') (xs := xs) (ys := ys)
        fun x hx y hy => veq_eqB (veq_total hO hL.bool (hall x hx) (hall y hy))
      have hv : Veq O P (.SetV B xs) (.SetV B' ys) true ↔ setEqB (eqB O P) xs ys = true :=
        ⟨fun h => veq_unique E h, fun h => h ▸ E⟩
      rw [hv]
      simp only [setEqB, Bool.and_eq_true, List.all_eq_true, List.any_eq_true]
      constructor
      · intro h
        cases h with
        | set R hR h1 h2 =>
          refine ⟨fun x hx => ?_, fun y hy => ?_⟩
          · obtain ⟨y, hy, r⟩ := h1 x hx
            refine ⟨y, hy, ?_⟩
            have v := (ih x hx (hys y hy)).1 (hR _ _ r)
            exact (veq_true_iff_eqB hO hL (hys y hy) (hxs x hx)).1
              (veq_symm hO hL.bool (hxs x hx) (hys y hy) v)
          · obtain ⟨x, hx, r⟩ := h2 y hy
            exact ⟨x, hx, (veq_true_iff_eqB hO hL (hxs x hx) (hys y hy)).1
              ((ih x hx (hys y hy)).1 (hR _ _ r))⟩
        | base hk => simp [baseKind] at hk
      · rintro ⟨h1, h2⟩
        refine .set (fun x y => x ∈ xs ∧ y ∈ ys ∧ Veq O P x y true)
          (fun x y ⟨hx, hy, v⟩ => (ih x hx (hys y hy)).2 v) (fun x hx => ?_) (fun y hy => ?_)
        · obtain ⟨y, hy, e⟩ := h1 x hx
          have v := (veq_true_iff_eqB hO hL (hys y hy) (hxs x hx)).2 e
          exact ⟨y, hy, hx, hy, veq_symm hO hL.bool (hys y hy) (hxs x hx) v⟩
        · obtain ⟨x, hx, e⟩ := h2 y hy
          exact ⟨x, hx, hx, hy, (veq_true_iff_eqB hO hL (hxs x hx) (hys y hy)).2 e⟩
  | bag h1 h2 =>
    cases hb with
    | bag _ _ =>
      exact ⟨fun h => by cases h with | bag e => exact e | base hk => simp [baseKind] at hk, .bag⟩
  | map h1 h2 h3 =>
    cases hb with
    | map _ _ _ =>
      exact ⟨fun h => by cases h with | map e => exact e | base hk => simp [baseKind] at hk, .map⟩
  | @adt s c tps ss vs hs hcn hF hl hvs ih =>
    cases hb with
    | @adt _ d _ ss' ws hs' hcn' hF' hl' hws =>
      by_cases hcd : c = d
      · subst hcd
        rw [hF] at hF'; cases hF'
        have hp : ∀ p ∈ vs.zip ws, ∃ T, HasS O P F (BoolRep O P Rep) T p.1 ∧
            HasS O P F (BoolRep O P Rep) T p.2 := fun p hp => by
          obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
          simp only [List.length_zip] at hi
          simp only [List.getElem_zip]
          exact ⟨ss[i]'(by omega), hvs _ (zip_get_mem i (by omega) (by omega)),
            hws _ (zip_get_mem i (by omega) (by omega))⟩
        have hv : Veq O P (.ADTV c tps vs) (.ADTV c tps ws) true ↔
            Ev (fun n => O.values_eq P n vs ws) true := by
          unfold Veq; rw [show (fun n => O.value_eq P n (.ADTV c tps vs) (.ADTV c tps ws)) =
            fun n => O.values_eq P n vs ws from funext fun n => by
              rw [ve_adt_none hO.toSoundRest hcn n]; simp]
        rw [hv, veq_list_true hO hL (hl.trans hl'.symm) hp]
        constructor
        · intro h
          cases h with
          | adt _ _ hxy =>
            intro p hp'
            obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp'
            simp only [List.length_zip] at hi
            simp only [List.getElem_zip]
            exact (ih (vs[i], ss[i]'(by omega)) (zip_get_mem i (by omega) (by omega))
              (hws (ws[i], ss[i]'(by omega)) (zip_get_mem i (by omega) (by omega)))).1
              (hxy (vs[i], ws[i]) (zip_get_mem i (by omega) (by omega)))
          | quot hc' => rw [hcn] at hc'; cases hc'
          | base hk => simp [baseKind] at hk
        · intro h
          refine .adt hcn (hl.trans hl'.symm) fun p hp' => ?_
          obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp'
          simp only [List.length_zip] at hi
          simp only [List.getElem_zip]
          exact (ih (vs[i], ss[i]'(by omega)) (zip_get_mem i (by omega) (by omega))
            (hws (ws[i], ss[i]'(by omega)) (zip_get_mem i (by omega) (by omega)))).2
            (h (vs[i], ws[i]) (zip_get_mem i (by omega) (by omega)))
      · have E : Veq O P (.ADTV c tps vs) (.ADTV d tps ws) false :=
          ev_const fun m => by rw [ve_adt_none hO.toSoundRest hcn m]; simp [hcd]
        constructor
        · intro h
          cases h with
          | adt _ _ _ => exact absurd rfl hcd
          | quot hc' => rw [hcn] at hc'; cases hc'
          | base hk => simp [baseKind] at hk
        · intro h; cases veq_unique h E
    | quot hs' hc' => rw [sort_equality_same hs hs'] at hcn; rw [hcn] at hc'; cases hc'
  | @quot s c f tps x hs hcf hx =>
    cases hb with
    | @quot _ d f' _ y hs' hcf' hy =>
      rw [← sort_equality_same hs hs', hcf] at hcf'; cases hcf'
      rw [veq_quot_true hO hcf]
      constructor
      · intro h
        cases h with
        | quot hc' e =>
          rw [hcf] at hc'; cases hc'
          exact e.bool (hx.2 x y hx.1 hy.1)
        | adt hc' => rw [hcf] at hc'; cases hc'
        | base hk => simp [baseKind] at hk
      · intro h; exact .quot hcf (.inl h)
    | adt hs' hc' => rw [← sort_equality_same hs hs', hcf] at hc'; cases hc'

end Bridge

/-! ## `XEq` is what the oracle answers of `ext_equal` -/

section Answer
variable {qa : Question → Bool}

theorem all_ext_equal_with_iff : ∀ {xs ys : List Value}, all_ext_equal_with O qa P xs ys = true ↔
    xs.length = ys.length ∧ ∀ p ∈ xs.zip ys, qa (.ext_equal P p.1 p.2) = true
  | [], [] => by simp [all_ext_equal_with]
  | [], _ :: _ => by simp [all_ext_equal_with]
  | _ :: _, [] => by simp [all_ext_equal_with]
  | x :: xs, y :: ys => by
    simp only [all_ext_equal_with, Bool.and_eq_true, all_ext_equal_with_iff, List.length_cons,
      Nat.add_right_cancel_iff, List.zip_cons_cons, List.mem_cons, forall_eq_or_imp]
    tauto

theorem ext_member_with_iff {v : Value} : ∀ {xs : List Value}, ext_member_with O qa P xs v = true ↔
    ∃ y ∈ xs, qa (.ext_equal P v y) = true
  | [] => by simp [ext_member_with]
  | x :: xs => by
    simp only [ext_member_with, Bool.or_eq_true, ext_member_with_iff, List.mem_cons,
      exists_eq_or_imp]

theorem ext_subset_with_iff {ys : List Value} : ∀ {xs : List Value}, ext_subset_with O qa P xs ys = true ↔
    ∀ x ∈ xs, ∃ y ∈ ys, qa (.ext_equal P x y) = true
  | [] => by simp [ext_subset_with]
  | x :: xs => by
    simp only [ext_subset_with, Bool.and_eq_true, ext_subset_with_iff, ext_member_with_iff,
      List.mem_cons, forall_eq_or_imp]

end Answer

section Ext
variable (hO : O.Sound) (hL : GLaws O P Rep) (hW : ∀ x y, O.WF (.ext_equal P x y))
include hO hL hW

omit hL in
theorem ext_rhs (x y : Value) :
    O.ext_equal P x y = O.rhsWith O.answer (.ext_equal P x y) :=
  ((hO.det_answer (hW x y)).rhs hO.consistent).symm

open Classical in
/-- On the values of a shape, the oracle answers `ext_equal` by `XEq`, where its answers to
`ext_equal` are well-founded. -/
theorem xeq_iff_ext_equal : ∀ (n : Nat) {T : Shape} {a b : Value}, sizeOf a + sizeOf b ≤ n →
    HasX O P F Rep T a → HasX O P F Rep T b → (XEq O P a b ↔ O.ext_equal P a b = true) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
  intro T a b hn ha hb
  rw [ext_rhs hO hW]
  cases ha with
  | base hk hr =>
    cases hb with
    | base hk' hr' =>
      have e : O.rhsWith O.answer (.ext_equal P a b) =
          decide (∃ fuel, decide (O.value_eq P fuel a b = .Ok true) = true) := by
        cases a <;> simp [baseKind] at hk <;> rfl
      rw [e, xeq_iff_veq (F := F) hO hL (.base hk hr) (.base hk' hr'), veq_iff hO]
      simp
  | bag h0 =>
    cases h0 with
    | @bag _ B xs h3 h4 =>
      cases hb with
      | bag hb' =>
        cases hb' with
        | @bag _ B' ys _ _ =>
          change _ ↔ decide _ = true
          rw [decide_eq_true_iff]
          constructor
          · intro h; cases h with
            | bag e => obtain ⟨n, hn⟩ := (veq_iff hO).1 e; exact ⟨n, by simp [hn]⟩
            | base hk => simp [baseKind] at hk
          · rintro ⟨n, hn⟩; exact .bag ((veq_iff hO).2 ⟨n, by simpa using hn⟩)
  | map h0 =>
    cases h0 with
    | @map _ _ kt vt xs d h3 h4 h5 =>
      cases hb with
      | map hb' =>
        cases hb' with
        | @map _ _ kt' vt' ys d' _ _ _ =>
          change _ ↔ decide _ = true
          rw [decide_eq_true_iff]
          constructor
          · intro h; cases h with
            | map e => obtain ⟨n, hn⟩ := (veq_iff hO).1 e; exact ⟨n, by simp [hn]⟩
            | base hk => simp [baseKind] at hk
          · rintro ⟨n, hn⟩; exact .map ((veq_iff hO).2 ⟨n, by simpa using hn⟩)
  | @tuple ss xs hl hxs =>
    cases hb with
    | @tuple _ ys hl' hys =>
      change _ ↔ all_ext_equal_with O O.answer P xs ys = true
      rw [all_ext_equal_with_iff]
      have key : ∀ p ∈ xs.zip ys, (XEq O P p.1 p.2 ↔ O.answer (.ext_equal P p.1 p.2) = true) := by
        intro p hp
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
        simp only [List.length_zip] at hi
        simp only [List.getElem_zip, Oracle.answer]
        have h1 := size_tuple (List.getElem_mem (l := xs) (n := i) (by omega))
        have h2 := size_tuple (List.getElem_mem (l := ys) (n := i) (by omega))
        exact ih _ (by omega) (Nat.le_refl _) (hxs (xs[i], ss[i]'(by omega)) (zip_get_mem i (by omega) (by omega)))
          (hys (ys[i], ss[i]'(by omega)) (zip_get_mem i (by omega) (by omega)))
      constructor
      · intro h; cases h with
        | tuple hlen hxy => exact ⟨hlen, fun p hp => (key p hp).1 (hxy p hp)⟩
        | base hk => simp [baseKind] at hk
      · rintro ⟨hlen, h⟩; exact .tuple hlen fun p hp => (key p hp).2 (h p hp)
  | @set S B xs hxs =>
    cases hb with
    | @set _ B' ys hys =>
      change _ ↔ (ext_subset_with O O.answer P xs ys && ext_subset_with O O.answer P ys xs) = true
      rw [Bool.and_eq_true, ext_subset_with_iff, ext_subset_with_iff]
      have key : ∀ {x y}, (x ∈ xs ∧ y ∈ ys) ∨ (x ∈ ys ∧ y ∈ xs) →
          (XEq O P x y ↔ O.answer (.ext_equal P x y) = true) := by
        intro x y h
        have hsz : sizeOf x + sizeOf y < n := by
          rcases h with ⟨hx, hy⟩ | ⟨hx, hy⟩ <;>
            (have := size_set (b := B) hx; have := size_set (b := B') hy;
             have := size_set (b := B) hy; have := size_set (b := B') hx; omega)
        have hx : HasX O P F Rep S x := by rcases h with ⟨hx, -⟩ | ⟨hx, -⟩; exact hxs x hx; exact hys x hx
        have hy : HasX O P F Rep S y := by rcases h with ⟨-, hy⟩ | ⟨-, hy⟩; exact hys y hy; exact hxs y hy
        exact ih _ hsz (Nat.le_refl _) hx hy
      constructor
      · intro h; cases h with
        | set R hR h1 h2 =>
          refine ⟨fun x hx => ?_, fun y hy => ?_⟩
          · obtain ⟨y, hy, r⟩ := h1 x hx
            exact ⟨y, hy, (key (.inl ⟨hx, hy⟩)).1 (hR _ _ r)⟩
          · obtain ⟨x, hx, r⟩ := h2 y hy
            refine ⟨x, hx, (key (.inr ⟨hy, hx⟩)).1 ?_⟩
            exact xeq_symm hO hL (hxs x hx) (hys y hy) (hR _ _ r)
        | base hk => simp [baseKind] at hk
      · rintro ⟨h1, h2⟩
        refine .set (fun x y => x ∈ xs ∧ y ∈ ys ∧ XEq O P x y) (fun _ _ h => h.2.2)
          (fun x hx => ?_) (fun y hy => ?_)
        · obtain ⟨y, hy, e⟩ := h1 x hx
          exact ⟨y, hy, hx, hy, (key (.inl ⟨hx, hy⟩)).2 e⟩
        · obtain ⟨x, hx, e⟩ := h2 y hy
          exact ⟨x, hx, hx, hy, xeq_symm hO hL (hys y hy) (hxs x hx) ((key (.inr ⟨hy, hx⟩)).2 e)⟩
  | @adt s c tps ss vs hs hcn hF hl hvs =>
    cases hb with
    | @adt _ d _ ss' ws hs' hcn' hF' hl' hws =>
      change _ ↔ (match sort_equality P c with
        | some f => _
        | none => (decide (c = d) && all_ext_equal_with O O.answer P vs ws)) = true
      rw [hcn]
      simp only [Bool.and_eq_true, decide_eq_true_eq, all_ext_equal_with_iff]
      by_cases hcd : c = d
      · subst hcd
        rw [hF] at hF'; cases hF'
        have key : ∀ p ∈ vs.zip ws, (XEq O P p.1 p.2 ↔ O.answer (.ext_equal P p.1 p.2) = true) := by
          intro p hp
          obtain ⟨S, h1, h2⟩ := zip_shapes hl hl' hp
          have m := List.of_mem_zip hp
          have s1 := List.sizeOf_lt_of_mem m.1
          have s2 := List.sizeOf_lt_of_mem m.2
          simp only [Value.ADTV.sizeOf_spec] at hn
          exact ih _ (by omega) (Nat.le_refl _) (hvs _ h1) (hws _ h2)
        constructor
        · intro h; cases h with
          | adt _ hlen hxy => exact ⟨rfl, hlen, fun p hp => (key p hp).1 (hxy p hp)⟩
          | quot hc' => rw [hcn] at hc'; cases hc'
          | base hk => simp [baseKind] at hk
        · rintro ⟨-, hlen, h⟩; exact .adt hcn hlen fun p hp => (key p hp).2 (h p hp)
      · constructor
        · intro h; cases h with
          | adt _ _ _ => exact absurd rfl hcd
          | quot hc' => rw [hcn] at hc'; cases hc'
          | base hk => simp [baseKind] at hk
        · rintro ⟨h, -⟩; exact absurd h hcd
    | quot hs' hc' => rw [sort_equality_same hs hs'] at hcn; rw [hcn] at hc'; cases hc'
  | @quot s c f tps x hs hcf hx =>
    cases hb with
    | @quot _ d f' _ y hs' hcf' hy =>
      change _ ↔ (match sort_equality P c with
        | some f => (decide (∃ fuel, decide (O.value_eq P fuel (.ADTV c tps [x]) (.ADTV d tps [y]) = .Ok true) = true) ||
          decide (∃ fuel t cenv, (decide (call O P false fuel f tps [] [x, y] = .Ok (.PropV t cenv)) &&
            O.answer (.prop_holds P cenv t)) = true))
        | none => _) = true
      rw [hcf]
      simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true]
      constructor
      · intro h; cases h with
        | quot hc' e =>
          rw [hcf] at hc'; cases hc'
          rcases e with ⟨n, hn⟩ | ⟨n, t, env, hn, ht⟩
          · exact .inl ⟨n, ve_adt_quot hO.toSoundRest hcf hn⟩
          · exact .inr ⟨n, t, env, hn, ht⟩
        | adt hc' => rw [hcf] at hc'; cases hc'
        | base hk => simp [baseKind] at hk
      · rintro (⟨n, hn⟩ | ⟨n, t, env, hn, ht⟩)
        · exact .quot hcf (.inl ⟨n, ve_adt_quot' hO.toSoundRest hcf hn⟩)
        · exact .quot hcf (.inr ⟨n, t, env, hn, ht⟩)
    | adt hs' hc' => rw [← sort_equality_same hs hs', hcf] at hc'; cases hc'

end Ext

end Inox.Quotient
