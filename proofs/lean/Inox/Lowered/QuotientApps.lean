/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Lowered.QuotientSig
public import Inox.Lowered.LowersStuck
import all Inox.Semantics

@[expose] public section


/-!
# The applications of function values next to quotients

An application of a function value of the input is lowered to a call of a dispatcher with the code
of the function value. Several function values may have one code, and with quotients several
arguments have one lowering, those of one class. The graph `appsBy` answers the dispatchers with the
lowering of the results, and needs that all these applications have results of one lowering
(`AppsAgree`). It is then what the lowering asks of the graph of the query (`appsBy_apps`), also where
applications get stuck (`appsBy_stuck`).

Where the values of the arguments and the results are compared, function values of one code have one
lowering of the results if the program finds the results equal on arguments that it finds equal
(`appsAgree_of_equal`), as the function values that the solver assumes congruent have.
-/

namespace Inox.Lowered

open Inox.Semantics
open Inox.Quotient (Veq Shape HasS Laws GLaws BoolRep)

/-- The dispatcher `g` takes the code `j` for the function value `w`. -/
def TakesCode (CT : DCodes) (C : Codes) (Cd : Vals) (g : Id) (j : Int) (w : Value) : Prop :=
  Cd g w ∧ ∃ B, codesAt CT g C j = some B ∧ B w

/-- The value `r` is a result of the application of a function value of the code `j` to values that
are lowered to `vs'`. -/
def AppAt (Gs : Graph) (O : Oracle) (Ps : Program) (S : LSig) (C : Codes) (Cd : Vals) (CT : DCodes)
    (g : Id) (ks : List LK) (j : Int) (vs' : List Value) (r : Value) : Prop :=
  ∃ w vs n, TakesCode CT C Cd g j w ∧ Has S.kinds Cd (.tuple ks) (.TupleV vs) ∧
    VKs S.cmap C ks vs vs' CT ∧ fapply Gs O Ps n w vs = .Ok r

/-- The value `r'` is the lowering of all the results of the applications of the function values of the
code `j`, to values that are lowered to `vs'`. There is one, and `r'` is one of the values `N` that the
query has of the kind `k` of the results. -/
def AppTo (Gs : Graph) (O : Oracle) (Ps : Program) (S : LSig) (C : Codes) (Cd : Vals) (CT : DCodes)
    (N : LK → Value → Prop) (g : Id) (ks : List LK) (k : LK) (j : Int) (vs' : List Value)
    (r' : Value) : Prop :=
  N k r' ∧ (∃ r, AppAt Gs O Ps S C Cd CT g ks j vs' r ∧ TVK S.cmap C CT k r r') ∧
    ∀ r, AppAt Gs O Ps S C Cd CT g ks j vs' r → VK S.cmap C k r r' CT

/-- The application of a function value of the code `j` to values that are lowered to `vs'` gets stuck. -/
def AppStuck (Gs : Graph) (O : Oracle) (Ps : Program) (S : LSig) (C : Codes) (Cd : Vals) (CT : DCodes)
    (g : Id) (ks : List LK) (j : Int) (vs' : List Value) : Prop :=
  ∃ w vs n, TakesCode CT C Cd g j w ∧ Has S.kinds Cd (.tuple ks) (.TupleV vs) ∧
    VKs S.cmap C ks vs vs' CT ∧ fapply Gs O Ps n w vs = .Stuck

open Classical in
/-- The function that a dispatcher of function values with arguments of the kinds `ks` and results of
the kind `k` is, on the graph of the lowered program: the lowering of the results of the
applications (`AppTo`), and no value where there is none. It gets stuck only where an application does. -/
noncomputable def appBy (Gs : Graph) (O : Oracle) (Ps : Program) (S : LSig) (C : Codes) (Cd : Vals)
    (CT : DCodes) (N : LK → Value → Prop) (g : Id) (ks : List LK) (k : LK) : List Value → Result Value
  | .IntV j :: vs' => if AppStuck Gs O Ps S C Cd CT g ks j vs' then .Stuck else
      answered (someOf (AppTo Gs O Ps S C Cd CT N g ks k j vs'))
  | _ => .OutOfFuel

/-- The graph that answers the dispatchers of `S` with the results of the applications, and the other
functions as `G`. -/
noncomputable def appsBy (Gs : Graph) (O : Oracle) (Ps : Program) (S : LSig) (C : Codes) (Cd : Vals)
    (CT : DCodes) (N : LK → Value → Prop) (G : Graph) : Graph where
  call g := match S.apps g with
  | some (ks, k) => some (appBy Gs O Ps S C Cd CT N g ks k)
  | none => G g
  app := G.app
  sel := G.sel

variable {Gs G : Graph} {O : Oracle} {Ps P : Program} {S : LSig} {C : Codes} {Cd : Vals} {CT : DCodes}
  {N : LK → Value → Prop}

instance [h : G.Unfolds] : (appsBy Gs O Ps S C Cd CT N G).Unfolds := ⟨h.app, fun _ _ => rfl, fun _ => rfl⟩

instance [h : G.Reads] : (appsBy Gs O Ps S C Cd CT N G).Reads := ⟨h.sel⟩

theorem appsBy_app {g : Id} {ks : List LK} {k : LK} (h : S.apps g = some (ks, k)) :
    appsBy Gs O Ps S C Cd CT N G g = some (appBy Gs O Ps S C Cd CT N g ks k) := by
  simp only [appsBy, h]

theorem appsBy_none {g : Id} (h : S.apps g = none) : appsBy Gs O Ps S C Cd CT N G g = G g := by
  simp only [appsBy, h]

/-- The function values of one code have results of the kind of the results, of one lowering, on
arguments of one lowering, and none gets stuck where another has a result. -/
def AppsAgree (Gs : Graph) (O : Oracle) (Ps : Program) (S : LSig) (C : Codes) (Cd : Vals)
    (CT : DCodes) (N : LK → Value → Prop) : Prop :=
  ∀ ⦃g ks k⦄, S.apps g = some (ks, k) → ∀ ⦃j w w'⦄, TakesCode CT C Cd g j w → TakesCode CT C Cd g j w' →
    ∀ ⦃vs us vs'⦄, Has S.kinds Cd (.tuple ks) (.TupleV vs) → Has S.kinds Cd (.tuple ks) (.TupleV us) →
      VKs S.cmap C ks vs vs' CT → VKs S.cmap C ks us vs' CT →
        ∀ ⦃n r⦄, fapply Gs O Ps n w vs = .Ok r → Has S.kinds Cd k r ∧
          (∃ r', N k r' ∧ TVK S.cmap C CT k r r') ∧
            ∀ m, fapply Gs O Ps m w' us ≠ .Stuck ∧ ∀ u, fapply Gs O Ps m w' us = .Ok u →
              ∀ r', VK S.cmap C k r r' CT → VK S.cmap C k u r' CT

/-- What a dispatcher answers is the lowering of the results of the applications. -/
theorem appBy_some {g : Id} {ks : List LK} {k : LK} {ws : List Value} {r' : Value}
    (h : appBy Gs O Ps S C Cd CT N g ks k ws = .Ok r') : N k r' ∧
      ∃ j vs' r, ws = .IntV j :: vs' ∧ AppAt Gs O Ps S C Cd CT g ks j vs' r ∧ VK S.cmap C k r r' CT ∧
        ∃ r0, AppAt Gs O Ps S C Cd CT g ks j vs' r0 ∧ TVK S.cmap C CT k r0 r' := by
  unfold appBy at h
  split at h
  · next j vs' =>
    split at h
    · cases h
    obtain ⟨h2, ⟨r, hr, ht⟩, h3⟩ := someOf_some (answered_ok h)
    exact ⟨h2, j, vs', r, rfl, hr, h3 r hr, r, hr, ht⟩
  · cases h

/-- The graph answers a call of a dispatcher as the input applies the function value, where the
applications of one code agree. -/
theorem appBy_ok (hA : AppsAgree Gs O Ps S C Cd CT N) {g : Id} {ks : List LK} {k : LK}
    (hg : S.apps g = some (ks, k)) {w : Value} {j : Int} (hw : TakesCode CT C Cd g j w)
    {vs vs' : List Value} (hvs : Has S.kinds Cd (.tuple ks) (.TupleV vs))
    (hv : VKs S.cmap C ks vs vs' CT) {n : Int} {r : Value} (hr : fapply Gs O Ps n w vs = .Ok r) :
    Has S.kinds Cd k r ∧ ∃ r', VK S.cmap C k r r' CT ∧
      appBy Gs O Ps S C Cd CT N g ks k (.IntV j :: vs') = .Ok r' := by
  obtain ⟨h1, ⟨r', hn, h2⟩, -⟩ := hA hg hw hw hvs hvs hv hv hr
  obtain ⟨u, h3, -, -, h4⟩ := someOf_ok (p := AppTo Gs O Ps S C Cd CT N g ks k j vs') (w := r')
    ⟨hn, ⟨r, ⟨w, vs, n, hw, hvs, hv, hr⟩, h2⟩, by
      rintro u ⟨w', us, m, hw', hus, hu, hr'⟩
      exact ((hA hg hw hw' hvs hus hv hu hr).2.2 m).2 u hr' _ h2.vk⟩
  refine ⟨h1, u, h4 r ⟨w, vs, n, hw, hvs, hv, hr⟩, ?_⟩
  rw [appBy, ite_eq_right, h3]
  · rfl
  · rintro ⟨w', us, m, hw', hus, hu, hr'⟩
    exact ((hA hg hw hw' hvs hus hv hu hr).2.2 m).1 hr'

/-- A call of a dispatcher gets stuck where the application does. -/
theorem appBy_stuck {g : Id} {ks : List LK} {k : LK} {w : Value} {j : Int} (hw : TakesCode CT C Cd g j w)
    {vs vs' : List Value} (hvs : Has S.kinds Cd (.tuple ks) (.TupleV vs))
    (hv : VKs S.cmap C ks vs vs' CT) {n : Int} (hr : fapply Gs O Ps n w vs = .Stuck) :
    appBy Gs O Ps S C Cd CT N g ks k (.IntV j :: vs') = .Stuck := by
  rw [appBy, ite_eq_left ⟨w, vs, n, hw, hvs, hv, hr⟩]

/-- A dispatcher never gets stuck where the applications of its function values have results. -/
theorem appBy_ns (hA : AppsAgree Gs O Ps S C Cd CT N) {g : Id} {ks : List LK} {k : LK}
    (hg : S.apps g = some (ks, k)) (h : ∀ j w, TakesCode CT C Cd g j w → ∀ vs,
      Has S.kinds Cd (.tuple ks) (.TupleV vs) → ∃ n r, fapply Gs O Ps n w vs = .Ok r) (ws : List Value) :
    appBy Gs O Ps S C Cd CT N g ks k ws ≠ .Stuck := by
  unfold appBy
  split
  · split
    · next hs =>
      obtain ⟨w, vs, n, hw, hvs, hv, hr⟩ := hs
      obtain ⟨m, r, hm⟩ := h _ w hw vs hvs
      exact fun _ => ((hA hg hw hw hvs hvs hv hv hm).2.2 n).1 hr
    · exact answered_ns _
  · simp

/-- What the lowering asks of the applications (`hApp` of `lowers_eval`) holds of a graph that answers
the dispatchers as `appsBy`. -/
theorem appsBy_apps (hA : AppsAgree Gs O Ps S C Cd CT N)
    (hG : ∀ g ks k, S.apps g = some (ks, k) → G g = some (appBy Gs O Ps S C Cd CT N g ks k)) :
    ∀ g ks k, S.apps g = some (ks, k) → ∀ w, Cd g w →
      ∀ j B, codesAt CT g C j = some B → B w →
      ∀ vs vs', Has S.kinds Cd (.tuple ks) (.TupleV vs) → VKs S.cmap C ks vs vs' CT →
        ∀ fuel r, fapply Gs O Ps fuel w vs = .Ok r → Has S.kinds Cd k r ∧
          ∃ r', VK S.cmap C k r r' CT ∧ ∃ gg, G g = some gg ∧ gg (.IntV j :: vs') = .Ok r' :=
  fun g ks k hg _ hw _ B hj hB _ _ hvs hv _ _ hr =>
    let ⟨h1, r', h2, h3⟩ := appBy_ok hA hg ⟨hw, B, hj, hB⟩ hvs hv hr
    ⟨h1, r', h2, _, hG g ks k hg, h3⟩

/-- What the lowering asks of the applications that get stuck (`PartialOk`) holds of such a graph. -/
theorem appsBy_stuck (hG : ∀ g ks k, S.apps g = some (ks, k) → G g = some (appBy Gs O Ps S C Cd CT N g ks k)) :
    ∀ g ks k, S.apps g = some (ks, k) → ∀ w, Cd g w → ∀ j B, codesAt CT g C j = some B → B w →
      ∀ vs vs', Has S.kinds Cd (.tuple ks) (.TupleV vs) → VKs S.cmap C ks vs vs' CT →
        ∀ fuel, fapply Gs O Ps fuel w vs = .Stuck →
          ∃ gg, G g = some gg ∧ gg (.IntV j :: vs') = .Stuck :=
  fun g ks k hg _ hw _ B hj hB _ _ hvs hv _ hr =>
    ⟨_, hG g ks k hg, appBy_stuck ⟨hw, B, hj, hB⟩ hvs hv hr⟩

/-! ## Function values with equal results -/

section
variable {E E' E'' : Id → Bool} {D : Id → List Ty} {σ : Id → Id}
  {F : Id → List Ty → Option (List Shape)} {Rep : Id → List Ty → Value → Prop}

mutual
/-- The kinds of representations over the datatypes of `E` are ones over those of a larger `E'`. -/
theorem repKind_le {E E' : Id → Bool} (h : ∀ s, E s = true → E' s = true) :
    ∀ {k : LK}, repKind E k = true → repKind E' k = true
  | .data s, hk => h s hk
  | .tuple ks, hk => repKinds_le h (ks := ks) hk
  | .mset _ e, hk => repKind_le h (k := e) hk
  | .mmap _ _ k w, hk => by
    simp only [repKind, Bool.and_eq_true] at hk ⊢; exact ⟨⟨repKind_le h hk.1.1, repKind_le h hk.1.2⟩, hk.2⟩
  | .int, _ | .bool, _ | .real, _ | .str, _ | .char, _ | .wrap _, _ => rfl
  | .bv _ _, hk | .sbv _, hk => hk
  | .any, hk | .prim, hk | .code _, hk | .unit, hk
  | .fn _ _, hk | .fp _ _, hk | .rm, hk | .tupd _ _, hk => by simp [repKind] at hk
theorem repKinds_le {E E' : Id → Bool} (h : ∀ s, E s = true → E' s = true) :
    ∀ {ks : List LK}, repKinds E ks = true → repKinds E' ks = true
  | [], _ => rfl
  | k :: ks, hk => by
    simp only [repKinds, Bool.and_eq_true] at hk ⊢
    exact ⟨repKind_le h hk.1, repKinds_le h hk.2⟩
end

/-- What the equality of the values of the kinds over the datatypes of `Eb` needs: these datatypes
are among those of the quotients (`sub`) and those that the lowered program compares (`cmp`), and the
values have shapes whose equivalences give Booleans (`shape`). -/
structure BoolKinds (O : Oracle) (Ps : Program) (T : Id → List Ty → Option (Id × List LK)) (Cd : Vals)
    (E E'' Eb : Id → Bool) (D : Id → List Ty) (σ : Id → Id) (F : Id → List Ty → Option (List Shape))
    (Rep : Id → List Ty → Value → Prop) : Prop where
  sub : ∀ s, Eb s = true → E s = true
  cmp : ∀ s, Eb s = true → E'' s = true
  shape : ∀ {k : LK} {v : Value}, repKind Eb k = true → Has T Cd k v →
    HasS O Ps F (BoolRep O Ps Rep) (kShape σ D k) v

variable {Eb : Id → Bool}

open Classical in
/-- Two values of a kind over the datatypes of `Eb` whose equality is kept have one lowering where
the program finds them equal, and only there. -/
theorem veq_low {K : CMap} (hO : O.Sound) (hQ : QuotKinds Ps K.kinds E D σ)
    (hS : RepKinds O Ps K.kinds Cd E D σ F Rep) (hL : GLaws O Ps Rep)
    (hB : BoolKinds O Ps K.kinds Cd E E'' Eb D σ F Rep)
    (hT : KindsFn K.kinds)
    (hK : ∀ c tps s ks, K.kinds c tps = some (s, ks) → E s = true → ∃ c', K c tps = some c')
    (hI : ∀ c tps d tps' c', K c tps = some c' → K d tps' = some c' → c = d)
    (hrep : C.rep = chosenRep O Ps F Rep) (hR : RepsOk O Ps P K.kinds Cd C.rep)
    (hq : KeepsEq O Ps P K.kinds Cd K C CT E' E'')
    {k : LK} (hm : keysIn E' k = true) (hk : repKind Eb k = true) {x y x' : Value} (hx : Has K.kinds Cd k x)
    (hy : Has K.kinds Cd k y) (h : VK K C k x x' CT) :
    Veq O Ps x y true ↔ VK K C k y x' CT := by
  have hel := hq.el (repKind_clK hB.cmp hm hk)
  constructor
  · rintro ⟨n, hn⟩
    obtain ⟨y', hy'⟩ := lowering_ex (CT := CT) hO hQ hS hL hT hK hI hrep hR (repKind_le hB.sub hk) hy
    have e := hel.eq ⟨hx, h⟩ ⟨hy, hy'⟩ (hn n (Int.le_refl _))
    exact (hel.right ⟨hy, hy'⟩ ⟨hx, h⟩ (of_decide_eq_true e.symm).symm).2
  · intro h'
    obtain ⟨r, n, hn⟩ := Inox.Quotient.veq_total hO hL.bool (hB.shape hk hx) (hB.shape hk hy)
    have e := hel.eq ⟨hx, h⟩ ⟨hy, h'⟩ (hn n (Int.le_refl _))
    simp only [decide_true] at e
    exact e ▸ ⟨n, hn⟩

/-- Lists of values of such kinds have one lowering only where the program finds them equal. -/
theorem veqs_low {K : CMap} (hO : O.Sound) (hQ : QuotKinds Ps K.kinds E D σ)
    (hS : RepKinds O Ps K.kinds Cd E D σ F Rep) (hL : GLaws O Ps Rep)
    (hB : BoolKinds O Ps K.kinds Cd E E'' Eb D σ F Rep)
    (hT : KindsFn K.kinds)
    (hK : ∀ c tps s ks, K.kinds c tps = some (s, ks) → E s = true → ∃ c', K c tps = some c')
    (hI : ∀ c tps d tps' c', K c tps = some c' → K d tps' = some c' → c = d)
    (hrep : C.rep = chosenRep O Ps F Rep) (hR : RepsOk O Ps P K.kinds Cd C.rep)
    (hq : KeepsEq O Ps P K.kinds Cd K C CT E' E'') :
    ∀ {ks : List LK} {xs ys xs' : List Value}, ks.all (keysIn E') = true → ks.all (repKind Eb) = true →
      Has K.kinds Cd (.tuple ks) (.TupleV xs) → Has K.kinds Cd (.tuple ks) (.TupleV ys) →
        VKs K C ks xs xs' CT → VKs K C ks ys xs' CT →
          List.Forall₂ (fun x y => Veq O Ps x y true) xs ys
  | [], _, _, _, _, _, h1, h2, _, _ => by cases h1; cases h2; exact .nil
  | k :: ks, _, _, xs', hm, hk, .tupleCons h1 h1', .tupleCons h2 h2', h3, h4 => by
    simp only [List.all_cons, Bool.and_eq_true] at hm hk
    match xs', h3, h4 with
    | _ :: _, h3, h4 =>
      exact .cons ((veq_low hO hQ hS hL hB hT hK hI hrep hR hq hm.1 hk.1 h1 h2 h3.1).2 h4.1)
        (veqs_low hO hQ hS hL hB hT hK hI hrep hR hq hm.2 hk.2 h1' h2' h3.2 h4.2)

/-- The function values of one code have results of one lowering, where the results are of a kind over the
datatypes of `Eb` whose equality is kept, and the program finds the results equal on arguments of one
lowering. -/
theorem appsAgree_of_equal (hO : O.Sound) (hQ : QuotKinds Ps S.kinds E D σ)
    (hS : RepKinds O Ps S.kinds Cd E D σ F Rep) (hL : GLaws O Ps Rep)
    (hB : BoolKinds O Ps S.kinds Cd E E'' Eb D σ F Rep)
    (hT : KindsFn S.kinds)
    (hK : ∀ c tps s ks, S.kinds c tps = some (s, ks) → E s = true → ∃ c', S.ctors c tps = some c')
    (hI : ∀ c tps d tps' c', S.ctors c tps = some c' → S.ctors d tps' = some c' → c = d)
    {G : LK → Prop} (hN : LowersTo S.cmap Cd C CT E N G)
    (hG : ∀ g ks k, S.apps g = some (ks, k) → G k)
    (hrep : C.rep = chosenRep O Ps F Rep) (hR : RepsOk O Ps P S.kinds Cd C.rep)
    (hq : KeepsEq O Ps P S.kinds Cd S.cmap C CT E' E'')
    (hk : ∀ g ks k, S.apps g = some (ks, k) → repKind Eb k = true)
    (hm : ∀ g ks k, S.apps g = some (ks, k) → keysIn E' k = true)
    (hA : ∀ {g ks k}, S.apps g = some (ks, k) → ∀ {j w w'}, TakesCode CT C Cd g j w →
      TakesCode CT C Cd g j w' → ∀ {vs us vs'}, Has S.kinds Cd (.tuple ks) (.TupleV vs) →
        Has S.kinds Cd (.tuple ks) (.TupleV us) → VKs S.cmap C ks vs vs' CT → VKs S.cmap C ks us vs' CT →
          ∀ {n r}, fapply Gs O Ps n w vs = .Ok r → Has S.kinds Cd k r ∧
            ∀ m, fapply Gs O Ps m w' us ≠ .Stuck ∧ ∀ u, fapply Gs O Ps m w' us = .Ok u →
              Has S.kinds Cd k u ∧ Veq O Ps r u true) :
    AppsAgree Gs O Ps S C Cd CT N := by
  intro g ks k hg j w w' hw hw' vs us vs' hvs hus hv hu n r hr
  have k2 := hk g ks k hg
  have m2 := hm g ks k hg
  obtain ⟨h1, h2⟩ := hA hg hw hw' hvs hus hv hu hr
  exact ⟨h1, lowering_to (K := S.cmap) hO hQ hS hL hN hrep hR (hG g ks k hg) (repKind_le hB.sub k2) h1,
    fun m => ⟨(h2 m).1, fun u hu r' h => let ⟨h3, h4⟩ := (h2 m).2 u hu
      (veq_low (K := S.cmap) hO hQ hS hL hB hT hK hI hrep hR hq m2 k2 h1 h3 h).1 h4⟩⟩

end

end Inox.Lowered
