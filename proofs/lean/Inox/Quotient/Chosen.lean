/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Quotient.CapRep
public import Inox.Quotient.Classes
public import Inox.Quotient.Lowering
public import Inox.Quotient.RespRep
public import Inox.Quotient.Typed
import all Inox.Semantics

@[expose] public section


/-!
# The values of quotients, lowered as the chosen members of their classes

A value of a quotient is lowered as the chosen member `ch` of its class is, constructor and
representation, the values of quotients in the representation in the same way (`LowQ`). The
lowered program has no equality of its own, so it compares two lowered values by their
representations. `keepsEq_lowQ'` shows that it compares them as the program compares the values,
by the equivalence, for quotients of any representation, also of quotients and of themselves:

- a class has one chosen member (`Choice`), so equal values are lowered to values that are equal;
- the representations of the chosen members of different classes aren't equal, as an equivalence
  holds of equal values, so they are lowered to different values.

The representations of a quotient either have a shape (`RS`), and are lowered as their values
are, or are lowered as `J` relates them, which tells apart those that the equivalence does:
representations that hold functions have no equality, and are lowered to codes.

The least members of the classes are such a choice (`choice_least`), and with it every value is
lowered (`lowQ_exists`): the values of quotients in the representation of a least member have
classes of smaller least members, also where a quotient holds values of itself.
-/

namespace Inox.Quotient
open Inox.Semantics Inox.Bridge

/-- A value of a quotient is lowered to the construction of the lowered representation of the
chosen member of its class. -/
inductive LowQ (Ps : Program) (RK : Ty → Ty → Prop) (K : Id → Option Id) (ch : Value → Value)
    (RS : Id → List Ty → Option Shape) (J : Value → Value → Prop) : Value → Value → Prop where
  | shape {a : Value} {c c' f : Id} {tps tps' : List Ty} {x x' : Value} {T : Shape} :
      ch a = .ADTV c tps [x] → K c = some c' → sort_equality Ps c = some f → RS f tps = some T →
      Lows Ps RK K (LowQ Ps RK K ch RS J) x x' → LowQ Ps RK K ch RS J a (.ADTV c' tps' [x'])
  | other {a : Value} {c c' f : Id} {tps tps' : List Ty} {x x' : Value} :
      ch a = .ADTV c tps [x] → K c = some c' → sort_equality Ps c = some f → RS f tps = none →
      J x x' → LowQ Ps RK K ch RS J a (.ADTV c' tps' [x'])

/-- `ch` chooses a member of each class of the values of each quotient. -/
structure Choice (O : Oracle) (P : Program) (F : Id → List Ty → Option (List Shape))
    (Rep : Id → List Ty → Value → Prop) (ch : Value → Value) : Prop where
  mem : ∀ s tps a, HasS O P F Rep (.adt s tps) a →
    HasS O P F Rep (.adt s tps) (ch a) ∧ Veq O P a (ch a) true
  eq : ∀ s tps a b, HasS O P F Rep (.adt s tps) a → HasS O P F Rep (.adt s tps) b →
    Veq O P a b true → ch a = ch b
  /-- The member that closures capture in place of a value is the one of `capRep`. -/
  cap : ∀ v, ch (.TupleV [v]) = .TupleV [capRep O P F Rep v]
  /-- Equivalent values have the same chosen member, where they are representations alike and the
  answers of the oracle are alike on equivalent questions. -/
  code : O.Respects → Respecting QEquiv.SQ O.answer → RespRep P Rep → ∀ {a b},
    equiv_value a b = true → ch a = ch b

section
variable {O : Oracle} {Ps P : Program} {F : Id → List Ty → Option (List Shape)}
  {Rep : Id → List Ty → Value → Prop} {RK : Ty → Ty → Prop} {K : Id → Option Id} {ch : Value → Value}
  {RS : Id → List Ty → Option Shape} {J : Value → Value → Prop}

/-- Two constructions of one field compare as their fields where the program has no equality of its
own. -/
theorem veq_wrap (hO : O.SoundRest) {c : Id} (hc : sort_equality P c = none) {tps tps' : List Ty}
    {x y : Value} {r : Bool} (h : Veq O P x y r) :
    Veq O P (.ADTV c tps [x]) (.ADTV c tps' [y]) r := by
  obtain ⟨N, hN⟩ := h
  refine ⟨N, fun m hm => ?_⟩
  have h1 := hN m hm
  dsimp only at h1 ⊢
  rw [ve_adt_none hO hc, ite_eq_left rfl, hO.values_eq]
  dsimp only
  rw [h1, hO.values_eq]
  cases r <;> rfl

/-- The equality of the lowered program compares lowered values of the quotients as the program
compares the values. -/
theorem keepsEq_lowQ' (hO : O.Sound) (hne : ∀ c, sort_equality P c = none)
    (hRK : KeysKept Ps P RK) (hK : ∀ c d c', K c = some c' → K d = some c' → c = d) (hL : Laws O Ps Rep)
    (hch : Choice O Ps F Rep ch)
    (hRS : ∀ f tps T x, RS f tps = some T → Rep f tps x → HasS O Ps F Rep T x)
    (hcongr : ∀ c f tps x y, sort_equality Ps c = some f → Rep f tps x → Rep f tps y →
      Veq O Ps x y true → ∃ n, call O Ps false n f tps [] [x, y] = .Ok (.BoolV true))
    (hJ1 : ∀ f tps x x' x'', RS f tps = none → Rep f tps x → J x x' → J x x'' → Veq O P x' x'' true)
    (hJ2 : ∀ c f tps x y x' y' n, sort_equality Ps c = some f → RS f tps = none → Rep f tps x →
      Rep f tps y → J x x' → J y y' →
      call O Ps false n f tps [] [x, y] = .Ok (.BoolV false) → Veq O P x' y' false) :
    KeepsEq O Ps P F Rep (LowQ Ps RK K ch RS J) := by
  have key : ∀ N, KeepsEqBelow O Ps P F Rep (LowQ Ps RK K ch RS J) N := by
    intro N
    induction N with
    | zero => exact fun _ _ _ _ _ _ h => absurd h (Nat.not_lt_zero _)
    | succ N ih =>
      intro s tps a a' b b' sa sb ha hb la lb
      obtain ⟨ma, ea⟩ := hch.mem _ _ _ ha
      obtain ⟨mb, eb⟩ := hch.mem _ _ _ hb
      obtain ⟨r, hr⟩ := veq_total hO hL ha hb
      refine ⟨r, hr, ?_⟩
      -- the comparison of the chosen members
      have hr' : Veq O Ps (ch a) (ch b) r :=
        veq_congr_right hO hL hb mb ma eb (veq_eucl hO hL ha ma hb ea hr)
      have inv : ∀ {v : Value} {c f : Id} {ts : List Ty} {x : Value},
          HasS O Ps F Rep (.adt s tps) v → v = .ADTV c ts [x] → sort_equality Ps c = some f →
          ts = tps ∧ ctorSort Ps c = some s ∧ Rep f ts x := by
        intro v c f ts x h e hc
        cases h with
        | adt _ h2 => cases e; rw [h2] at hc; cases hc
        | quot h1 h2 h3 => cases e; rw [h2] at hc; cases hc; exact ⟨rfl, h1, h3⟩
      -- the comparison of the lowered representations, where the constructors are the same
      have fin : ∀ {c d c' d' f g : Id} {ts us ts' us' : List Ty} {x y x' y' : Value},
          ch a = .ADTV c ts [x] → ch b = .ADTV d us [y] → K c = some c' → K d = some d' →
          sort_equality Ps c = some f → sort_equality Ps d = some g →
          (g = f → us = ts → Rep f ts x → Rep f ts y →
            (x = y → Veq O P x' y' true) ∧
              (∀ n, call O Ps false n f ts [] [x, y] = .Ok (.BoolV false) → Veq O P x' y' false)) →
          Veq O P (.ADTV c' ts' [x']) (.ADTV d' us' [y']) r := by
        intro c d c' d' f g ts us ts' us' x y x' y' e1 e2 k1 k2 q1 q2 h
        obtain ⟨rfl, s1, r1⟩ := inv ma e1 q1
        obtain ⟨rfl, s2, r2⟩ := inv mb e2 q2
        have hfg : g = f := by
          have := (sort_equality_same s1 s2).symm.trans q1; rw [q2] at this; cases this; rfl
        subst hfg
        obtain ⟨t, f'⟩ := h rfl rfl r1 r2
        cases r with
        | true =>
          have e := hch.eq _ _ _ _ ha hb hr
          rw [e1, e2] at e; cases e
          rw [k1] at k2; cases k2
          exact veq_wrap hO.toSoundRest (hne _) (t rfl)
        | false =>
          by_cases hcd : c' = d'
          · subst hcd
            rw [e1, e2] at hr'
            obtain ⟨n, hn⟩ := hr'.at
            exact veq_wrap hO.toSoundRest (hne _) (f' n (ve_adt_quot' hO.toSoundRest q1 hn))
          · exact ev_const fun m => by simp only [ve_adt_none hO.toSoundRest (hne _), hcd, ite_false]
      cases la with
      | @shape _ c c' f _ _ x x' T e1 k1 q1 h1 l1 =>
        have zx := Nat.lt_of_lt_of_le (size_adt List.mem_cons_self) (Nat.le_of_lt_succ sa)
        cases lb with
        | @shape _ d d' g _ _ y y' T' e2 k2 q2 h2 l2 =>
          have zy := Nat.lt_of_lt_of_le (size_adt List.mem_cons_self) (Nat.le_of_lt_succ sb)
          refine fin e1 e2 k1 k2 q1 q2 fun hg ht r1 r2 => ?_
          subst hg ht
          rw [h1] at h2; cases h2
          have sx := hRS _ _ _ _ h1 r1
          have sy := hRS _ _ _ _ h1 r2
          obtain ⟨r2', a1, a2⟩ :=
            lows_veq_below hO.toSoundRest hne hRK hK N ih T x x' y y' zx zy sx sy l1 l2
          refine ⟨fun e => ?_, fun n hn => ?_⟩
          · subst e
            cases veq_unique a1 (veq_refl hO hL sx)
            exact a2
          · cases r2' with
            | false => exact a2
            | true =>
              obtain ⟨m, hm⟩ := hcongr _ _ _ _ _ q1 r1 r2 a1
              have := (call_mono_all hO (Int.le_max_left n m) _ _ _ _).ok hn
              rw [(call_mono_all hO (Int.le_max_right n m) _ _ _ _).ok hm] at this
              cases this
        | other e2 k2 q2 h2 l2 =>
          refine fin e1 e2 k1 k2 q1 q2 fun hg ht _ _ => ?_
          subst hg ht; rw [h1] at h2; cases h2
      | other e1 k1 q1 h1 l1 =>
        cases lb with
        | shape e2 k2 q2 h2 l2 =>
          refine fin e1 e2 k1 k2 q1 q2 fun hg ht _ _ => ?_
          subst hg ht; rw [h1] at h2; cases h2
        | other e2 k2 q2 h2 l2 =>
          refine fin e1 e2 k1 k2 q1 q2 fun hg ht r1 r2 => ?_
          subst hg ht
          exact ⟨fun e => by subst e; exact hJ1 _ _ _ _ _ h1 r1 l1 l2,
            fun n hn => hJ2 _ _ _ _ _ _ _ n q1 h1 r1 r2 l1 l2 hn⟩
  exact fun s tps a a' b b' => key (sizeOf a' + sizeOf b' + 1) s tps a a' b b' (by omega) (by omega)

/-! ## The least member of a class -/

/-- `x` is a member of the class of `a`, a value of the shape of a sort, and none is smaller. -/
def Least (O : Oracle) (P : Program) (F : Id → List Ty → Option (List Shape))
    (Rep : Id → List Ty → Value → Prop) (a x : Value) : Prop :=
  ∃ s tps, HasS O P F Rep (.adt s tps) a ∧ HasS O P F Rep (.adt s tps) x ∧ Veq O P a x true ∧
    ∀ y, HasS O P F Rep (.adt s tps) y → Veq O P a y true → sizeOf x ≤ sizeOf y

/-- A chosen member of the class of a value, of the least size, so that the values of quotients in
its representation have smaller chosen members (`lowQ_exists`), and the member that closures capture in place
of a value (`capRep`). -/
noncomputable def least (O : Oracle) (P : Program) (F : Id → List Ty → Option (List Shape))
    (Rep : Id → List Ty → Value → Prop) (a : Value) : Value :=
  withCaps (capRep O P F Rep) (fun a => Classical.epsilon (Least O P F Rep a)) a

/-- A value has the shape of the values of one sort at most. -/
theorem hasS_adt_unique {s s' : Id} {tps tps' : List Ty} {v : Value}
    (h : HasS O Ps F Rep (.adt s tps) v) (h' : HasS O Ps F Rep (.adt s' tps') v) :
    s = s' ∧ tps = tps' := by
  cases h with
  | adt h1 => cases h' with
    | adt h2 => rw [h1] at h2; cases h2; exact ⟨rfl, rfl⟩
    | quot h2 => rw [h1] at h2; cases h2; exact ⟨rfl, rfl⟩
  | quot h1 => cases h' with
    | adt h2 => rw [h1] at h2; cases h2; exact ⟨rfl, rfl⟩
    | quot h2 => rw [h1] at h2; cases h2; exact ⟨rfl, rfl⟩

theorem least_spec (hO : O.Sound) (hL : Laws O Ps Rep) {s : Id} {tps : List Ty} {a : Value}
    (ha : HasS O Ps F Rep (.adt s tps) a) : Least O Ps F Rep a (least O Ps F Rep a) := by
  have e : least O Ps F Rep a = Classical.epsilon (Least O Ps F Rep a) := by cases ha <;> rfl
  rw [e]
  refine Classical.epsilon_spec (p := Least O Ps F Rep a) ?_
  have ex : ∀ n x, sizeOf x ≤ n → HasS O Ps F Rep (.adt s tps) x → Veq O Ps a x true →
      ∃ z, Least O Ps F Rep a z := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro x hn hx hax
      by_cases h : ∀ y, HasS O Ps F Rep (.adt s tps) y → Veq O Ps a y true → sizeOf x ≤ sizeOf y
      · exact ⟨x, s, tps, ha, hx, hax, h⟩
      · obtain ⟨y, h⟩ := Classical.not_forall.1 h
        obtain ⟨hy, h⟩ := Classical.not_imp.1 h
        obtain ⟨hay, h⟩ := Classical.not_imp.1 h
        exact ih (sizeOf y) (by omega) y (Nat.le_refl _) hy hay
  exact ex _ a (Nat.le_refl _) ha (veq_refl hO hL ha)

/-- The least members are a choice of a member of each class. -/
theorem choice_least (hO : O.Sound) (hL : Laws O Ps Rep) :
    Choice O Ps F Rep (least O Ps F Rep) where
  mem s tps a ha := by
    obtain ⟨s', tps', h1, h2, h3, -⟩ := least_spec hO hL ha
    obtain ⟨rfl, rfl⟩ := hasS_adt_unique ha h1
    exact ⟨h2, h3⟩
  cap _ := rfl
  eq s tps a b ha hb h := by
    have e : ∀ {a}, HasS O Ps F Rep (.adt s tps) a →
        least O Ps F Rep a = Classical.epsilon (Least O Ps F Rep a) := fun h => by cases h <;> rfl
    rw [e ha, e hb]
    congr 1
    funext x
    have go : ∀ {a b : Value}, HasS O Ps F Rep (.adt s tps) a → HasS O Ps F Rep (.adt s tps) b →
        Veq O Ps a b true → Least O Ps F Rep a x → Least O Ps F Rep b x := by
      rintro a b ha hb h ⟨s', tps', h1, h2, h3, h4⟩
      obtain ⟨rfl, rfl⟩ := hasS_adt_unique ha h1
      exact ⟨s, tps, hb, h2, veq_eucl hO hL ha hb h2 h h3,
        fun y hy hby => h4 y hy (veq_trans hO hL ha hb hy h hby)⟩
    exact propext ⟨go ha hb h, go hb ha (veq_symm hO hL ha hb h)⟩
  code hR hqa hs := by
    intro a b hab
    refine withCaps_ev hab (capRep_ev hR hqa hs) ?_
    congr 1
    funext x
    have go : ∀ {a b : Value}, equiv_value a b = true → Least O Ps F Rep a x →
        Least O Ps F Rep b x := by
      rintro a b hab ⟨s, tps, h1, h2, h3, h4⟩
      exact ⟨s, tps, hasS_ev hR hs h1 hab, h2, (veq_ev hR hab).1 h3,
        fun y hy hby => h4 y hy ((veq_ev hR hab).2 hby)⟩
    exact propext ⟨go hab, go (Equivalent.eqv_symm hab)⟩

/-- The lists of values that are each related to some value are the first components of a list of
related pairs. -/
theorem exists_pairs {α β : Type} {R : α → β → Prop} : ∀ {xs : List α}, (∀ x ∈ xs, ∃ y, R x y) →
    ∃ ps : List (α × β), ps.map (·.1) = xs ∧ ∀ p ∈ ps, R p.1 p.2
  | [], _ => ⟨[], rfl, fun _ h => by cases h⟩
  | x :: xs, h => by
    obtain ⟨y, hy⟩ := h x List.mem_cons_self
    obtain ⟨ps, rfl, hp⟩ := exists_pairs fun z hz => h z (List.mem_cons_of_mem _ hz)
    exact ⟨(x, y) :: ps, rfl, fun p hm => by
      rcases List.mem_cons.1 hm with rfl | hm
      · exact hy
      · exact hp p hm⟩

/-- Every value of a shape is lowered, where the constructors of the program are, and the
representations without a shape. -/
theorem lowQ_exists (hO : O.Sound) (hL : Laws O Ps Rep)
    (hK : ∀ c s, ctorSort Ps c = some s → ∃ c', K c = some c')
    (hRS : ∀ f tps T x, RS f tps = some T → Rep f tps x → HasS O Ps F Rep T x)
    (hJ : ∀ f tps x, RS f tps = none → Rep f tps x → ∃ x', J x x')
    (hM : ∀ {kt : Ty} {A B : Shape} {v : Value}, HasS O Ps F Rep (.map kt A B) v →
      ∀ {a b xs d}, v = .MapV a b xs d → ∃ a', RK a a') :
    ∀ (N : Nat) (T : Shape) (a : Value), sizeOf a < N → HasS O Ps F Rep T a →
      ∃ a', Lows Ps RK K (LowQ Ps RK K (least O Ps F Rep) RS J) a a'
  | 0, _, _, h, _ => absurd h (Nat.not_lt_zero _)
  | N + 1, T, a, sa, ha => by
    have ih := lowQ_exists hO hL hK hRS hJ hM N
    have hA := ha
    cases ha with
    | base h => exact ⟨_, .base h⟩
    | @tuple ss xs hl h =>
      obtain ⟨ps, rfl, hp⟩ := exists_pairs (xs := xs) fun x hx => by
        obtain ⟨t, -, hm⟩ := mem_zip_left hl x hx
        exact ih t x (Nat.lt_of_lt_of_le (size_tuple hx) (Nat.le_of_lt_succ sa)) (h _ hm)
      exact ⟨_, .tuple hp⟩
    | @set S b xs h =>
      obtain ⟨ps, rfl, hp⟩ := exists_pairs (xs := xs) fun x hx =>
        ih S x (Nat.lt_of_lt_of_le (size_set hx) (Nat.le_of_lt_succ sa)) (h x hx)
      exact ⟨_, .set (b' := b) hp⟩
    | @bag S b xs h _ =>
      obtain ⟨ps, hps, hp⟩ := exists_pairs (xs := xs)
        (R := fun e (e' : BagEntry) => ∃ x x' n, e = .BagEntry x n ∧ e' = .BagEntry x' n ∧
          Lows Ps RK K (LowQ Ps RK K (least O Ps F Rep) RS J) x x')
        fun e he => by
          obtain ⟨x, n⟩ := e
          obtain ⟨x', hx'⟩ := ih S x (Nat.lt_of_lt_of_le (size_bag he) (Nat.le_of_lt_succ sa)) (h x n he)
          exact ⟨_, x, x', n, rfl, rfl, hx'⟩
      obtain ⟨qs, hq, hr⟩ : ∃ qs : List ((Value × Value) × Int), bagL qs = xs ∧
          ∀ q ∈ qs, Lows Ps RK K (LowQ Ps RK K (least O Ps F Rep) RS J) q.1.1 q.1.2 := by
        refine ⟨ps.map fun p => match p with
          | (.BagEntry x n, .BagEntry x' _) => ((x, x'), n), ?_, ?_⟩
        · rw [← hps, bagL, List.map_map]
          refine List.map_congr_left fun p hm => ?_
          obtain ⟨x, x', n, e1, e2, -⟩ := hp p hm
          obtain ⟨p1, p2⟩ := p; cases e1; cases e2; rfl
        · intro q hq
          obtain ⟨p, hm, rfl⟩ := List.mem_map.1 hq
          obtain ⟨x, x', n, e1, e2, l⟩ := hp p hm
          obtain ⟨p1, p2⟩ := p; cases e1; cases e2; exact l
      subst hq
      exact ⟨_, .bag (b' := b) hr⟩
    | @map kt0 A B kt vt xs d hk hv hd i1 hC tx =>
      obtain ⟨kt', hfree⟩ := hM hA rfl
      obtain ⟨ps, hps, hp⟩ := exists_pairs (xs := xs)
        (R := fun e (e' : MapEntry) => ∃ x x' w w', e = .MapEntry x w ∧ e' = .MapEntry x' w' ∧
          Lows Ps RK K (LowQ Ps RK K (least O Ps F Rep) RS J) x x' ∧
          Lows Ps RK K (LowQ Ps RK K (least O Ps F Rep) RS J) w w')
        fun e he => by
          obtain ⟨x, w⟩ := e
          obtain ⟨x', hx'⟩ := ih A x
            (Nat.lt_of_lt_of_le (size_map_key he) (Nat.le_of_lt_succ sa)) (hk x w he)
          obtain ⟨w', hw'⟩ := ih B w
            (Nat.lt_of_lt_of_le (size_map_val he) (Nat.le_of_lt_succ sa)) (hv x w he)
          exact ⟨_, x, x', w, w', rfl, rfl, hx', hw'⟩
      obtain ⟨d', hd'⟩ := ih B d (Nat.lt_of_lt_of_le size_map_default (Nat.le_of_lt_succ sa)) hd
      obtain ⟨qs, hq, h1, h2⟩ : ∃ qs : List ((Value × Value) × (Value × Value)), mapL qs = xs ∧
          (∀ q ∈ qs, Lows Ps RK K (LowQ Ps RK K (least O Ps F Rep) RS J) q.1.1 q.1.2) ∧
          ∀ q ∈ qs, Lows Ps RK K (LowQ Ps RK K (least O Ps F Rep) RS J) q.2.1 q.2.2 := by
        refine ⟨ps.map fun p => match p with
          | (.MapEntry x w, .MapEntry x' w') => ((x, x'), (w, w')), ?_, ?_, ?_⟩
        · rw [← hps, mapL, List.map_map]
          refine List.map_congr_left fun p hm => ?_
          obtain ⟨x, x', w, w', e1, e2, -⟩ := hp p hm
          obtain ⟨p1, p2⟩ := p; cases e1; cases e2; rfl
        all_goals
          intro q hq
          obtain ⟨p, hm, rfl⟩ := List.mem_map.1 hq
          obtain ⟨x, x', w, w', e1, e2, l1, l2⟩ := hp p hm
          obtain ⟨p1, p2⟩ := p; cases e1; cases e2; first | exact l1 | exact l2
      subst hq
      exact ⟨_, .map (a' := kt') (b' := vt) h1 h2 hd' hfree⟩
    | @adt s c tps ss vs hs he _ hl h =>
      obtain ⟨c', hc'⟩ := hK c s hs
      obtain ⟨ps, rfl, hp⟩ := exists_pairs (xs := vs) fun x hx => by
        obtain ⟨t, -, hm⟩ := mem_zip_left hl x hx
        exact ih t x (Nat.lt_of_lt_of_le (size_adt hx) (Nat.le_of_lt_succ sa)) (h _ hm)
      exact ⟨_, .adt (tps' := tps) he hc' hp⟩
    | @quot s c f tps x hs he hr =>
      obtain ⟨s', tps', h1, h2, -, h4⟩ := least_spec hO hL hA
      obtain ⟨rfl, rfl⟩ := hasS_adt_unique hA h1
      have hle := h4 _ hA (veq_refl hO hL hA)
      generalize hl : least O Ps F Rep (.ADTV c tps [x]) = l at h2 hle
      cases h2 with
      | adt k1 k2 => have := (sort_equality_same k1 hs).trans he; rw [k2] at this; cases this
      | @quot _ d g _ y k1 k2 k3 =>
        obtain ⟨d', hd'⟩ := hK d _ k1
        have sy : sizeOf y < N := Nat.lt_of_lt_of_le (size_adt (c := d) (tps := tps) (x := y)
          List.mem_cons_self) (Nat.le_trans hle (Nat.le_of_lt_succ sa))
        cases hR : RS g tps with
        | some T =>
          obtain ⟨y', hy'⟩ := ih T y sy (hRS _ _ _ _ hR k3)
          exact ⟨_, .quot he (.shape (tps' := tps) hl hd' k2 hR hy')⟩
        | none =>
          obtain ⟨y', hy'⟩ := hJ _ _ _ hR k3
          exact ⟨_, .quot he (.other (tps' := tps) hl hd' k2 hR hy')⟩

/-! ## The laws of a program make its equivalences hold of equal representations -/

/-- A value that can't be told apart from a Boolean is that Boolean. -/
theorem sameV_bool (hO : O.Sound) {b : Bool} {w : Value} (h : SameV O Ps (.BoolV b) w) :
    w = .BoolV b := by
  suffices H : ∀ {v w}, SameV O Ps v w → v = .BoolV b → w = .BoolV b from H h rfl
  intro v w h hv
  induction h with
  | refl => exact hv
  | code h1 _ h2 ih =>
    subst hv
    cases ih (h1.scalar rfl)
    exact h2.scalar rfl
  | tuple | adt | set | bag | map | lookups | closure | prop => cases hv
  | @eq v w h =>
    subst hv
    obtain ⟨n, hn⟩ := h.at
    rw [hO.value_eq] at hn
    cases w <;> simp at hn
    rw [hn]

/-- An equivalence that the program respects holds of representations that can't be told apart. -/
theorem equiv_of_sameV {Rep' : Id → List Ty → Value → Prop} (hO : O.Sound)
    (hQ : QuotientLaws Rep' O Ps)
    (hT : ∀ c f tps x y, sort_equality Ps c = some f → Rep' f tps x →
      Rep' f tps y → TypedArgs O Ps f tps [] [x, y]) {c f : Id} {tps : List Ty}
    {x y : Value} (hc : sort_equality Ps c = some f) (hx : BoolRep O Ps Rep' f tps x)
    (hy : Rep' f tps y) (h : SameV O Ps x y) :
    ∃ n, call O Ps false n f tps [] [x, y] = .Ok (.BoolV true) := by
  obtain ⟨n, hn⟩ := hQ.laws.refl _ _ _ _ hc hx
  have hxx := hT _ _ _ _ _ hc hx.1 hx.1
  obtain ⟨m, w, hm, hw⟩ := (hQ.congr f tps [] [x, x] [x, y] (readFn_two hxx) hxx
    (hT _ _ _ _ _ hc hx.1 hy) (.cons (.refl _) (.cons h .nil))).1 n _ hn
  cases sameV_bool hO hw
  exact ⟨m, hm⟩

end

end Inox.Quotient
