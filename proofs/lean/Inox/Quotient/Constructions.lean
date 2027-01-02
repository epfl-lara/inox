/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Quotient.Chosen
import all Inox.Semantics

@[expose] public section


/-!
# The constructions of values of quotients, lowered

The lowered program constructs a value `abs(r)` of a quotient from the lowered representation of
`r` (`BuiltQ`), which isn't how the value is lowered: that is by the chosen member of its class
(`LowQ`). The class function `absC` of a sort at type arguments, the function `quotient-class` of
the solver, maps the one to the other. The lowered construction doesn't say which value of the
source it is of, but all those that it may be of are in one class (`built_eq`), so `absC` has the
lowering of the class as its result, up to the equality of the lowered program:

- the class function maps a lowered construction to the lowering of its class (`absC_built`);
- the lowering of a class is mapped to itself (`absC_low`).

The function is of one instance of the sort: representations of two instances, such as the empty
sets of integers and of Booleans, may be lowered to one value, and have different classes.
-/

namespace Inox.Quotient
open Inox.Semantics Inox.Bridge

/-- The representation `x` of a quotient of equivalence `f` is lowered to `x'`. -/
def LowRep (Ps : Program) (RK : Ty → Ty → Prop) (K : Id → Option Id) (ch : Value → Value)
    (RS : Id → List Ty → Option Shape) (J : Value → Value → Prop) (f : Id) (tps : List Ty)
    (x x' : Value) : Prop :=
  (∃ T, RS f tps = some T ∧ Lows Ps RK K (LowQ Ps RK K ch RS J) x x') ∨ (RS f tps = none ∧ J x x')

/-- `t` is the construction, in the lowered program, of the value `a` of a quotient. -/
def BuiltQ (Ps : Program) (RK : Ty → Ty → Prop) (K : Id → Option Id) (ch : Value → Value)
    (RS : Id → List Ty → Option Shape) (J : Value → Value → Prop) (a t : Value) : Prop :=
  ∃ c f tps x c' tps' x', a = .ADTV c tps [x] ∧ sort_equality Ps c = some f ∧ K c = some c' ∧
    t = .ADTV c' tps' [x'] ∧ LowRep Ps RK K ch RS J f tps x x'

/-- A value is lowered to the construction of the chosen member of its class. -/
theorem lowQ_built {Ps : Program} {RK : Ty → Ty → Prop} {K : Id → Option Id} {ch : Value → Value}
    {RS : Id → List Ty → Option Shape} {J : Value → Value → Prop} {a w : Value} :
    LowQ Ps RK K ch RS J a w ↔ BuiltQ Ps RK K ch RS J (ch a) w := by
  constructor
  · intro h
    cases h with
    | shape e k q r l => exact ⟨_, _, _, _, _, _, _, e, q, k, rfl, .inl ⟨_, r, l⟩⟩
    | other e k q r l => exact ⟨_, _, _, _, _, _, _, e, q, k, rfl, .inr ⟨r, l⟩⟩
  · rintro ⟨c, f, tps, x, c', tps', x', e, q, k, rfl, ⟨T, r, l⟩ | ⟨r, l⟩⟩
    · exact .shape e k q r l
    · exact .other e k q r l

/-- The class function of the sort `s` at `tps`, on the lowered constructions of its values. -/
noncomputable def absC (O : Oracle) (Ps : Program) (F : Id → List Ty → Option (List Shape))
    (Rep : Id → List Ty → Value → Prop) (RK : Ty → Ty → Prop) (K : Id → Option Id)
    (ch : Value → Value) (RS : Id → List Ty → Option Shape) (J : Value → Value → Prop) (s : Id) (tps : List Ty)
    (t : Value) : Value :=
  Classical.epsilon fun w =>
    ∃ a, HasS O Ps F Rep (.adt s tps) a ∧ BuiltQ Ps RK K ch RS J a t ∧ LowQ Ps RK K ch RS J a w

section
variable {O : Oracle} {Ps P : Program} {F : Id → List Ty → Option (List Shape)}
  {Rep : Id → List Ty → Value → Prop} {RK : Ty → Ty → Prop} {K : Id → Option Id} {ch : Value → Value}
  {RS : Id → List Ty → Option Shape} {J : Value → Value → Prop}
  (hO : O.Sound) (hne : ∀ c, sort_equality P c = none) (hRK : KeysKept Ps P RK)
  (hK : ∀ c d c', K c = some c' → K d = some c' → c = d) (hL : Laws O Ps Rep)
  (hch : Choice O Ps F Rep ch)
  (hRS : ∀ f tps T x, RS f tps = some T → Rep f tps x → HasS O Ps F Rep T x)
  (hcongr : ∀ c f tps x y, sort_equality Ps c = some f → Rep f tps x → Rep f tps y →
    Veq O Ps x y true → ∃ n, call O Ps false n f tps [] [x, y] = .Ok (.BoolV true))
  (hJ1 : ∀ f tps x x' x'', RS f tps = none → Rep f tps x → J x x' → J x x'' → Veq O P x' x'' true)
  (hJ2 : ∀ c f tps x y x' y' n, sort_equality Ps c = some f → RS f tps = none → Rep f tps x →
    Rep f tps y → J x x' → J y y' →
    call O Ps false n f tps [] [x, y] = .Ok (.BoolV false) → Veq O P x' y' false)
include hO hne hRK hK hL hch hRS hcongr hJ1 hJ2

/-- The values that have one lowered construction are in one class. -/
theorem built_eq {s : Id} {tps : List Ty} {a b t : Value} (ha : HasS O Ps F Rep (.adt s tps) a)
    (hb : HasS O Ps F Rep (.adt s tps) b) (la : BuiltQ Ps RK K ch RS J a t)
    (lb : BuiltQ Ps RK K ch RS J b t) : Veq O Ps a b true := by
  have hQ := keepsEq_lowQ' hO hne hRK hK hL hch hRS hcongr hJ1 hJ2
  obtain ⟨c, f, ts, x, c', ts', x', rfl, q1, k1, rfl, l1⟩ := la
  obtain ⟨d, g, us, y, d', us', y', rfl, q2, k2, e, l2⟩ := lb
  cases e
  cases hK _ _ _ k1 k2
  rw [q1] at q2; cases q2
  have rep : ∀ {ts : List Ty} {x : Value}, HasS O Ps F Rep (.adt s tps) (.ADTV c ts [x]) →
      ts = tps ∧ Rep f ts x := by
    intro ts x h
    cases h with
    | adt _ h => rw [q1] at h; cases h
    | quot _ h r => rw [q1] at h; cases h; exact ⟨rfl, r⟩
  obtain ⟨rfl, r1⟩ := rep ha
  obtain ⟨rfl, r2⟩ := rep hb
  refine (veq_quot_true hO q1).2 ?_
  rcases l1 with ⟨T, h1, l1⟩ | ⟨h1, l1⟩ <;> rcases l2 with ⟨T', h2, l2⟩ | ⟨h2, l2⟩
  · rw [h1] at h2; cases h2
    have sx := hRS _ _ _ _ h1 r1
    have sy := hRS _ _ _ _ h1 r2
    obtain ⟨r, a1, a2⟩ := lows_veq hO.toSoundRest hne hRK hK hQ sx sx l1 l1
    cases veq_unique a1 (veq_refl hO hL sx)
    obtain ⟨r, b1, b2⟩ := lows_veq hO.toSoundRest hne hRK hK hQ sx sy l1 l2
    cases veq_unique a2 b2
    exact hcongr _ _ _ _ _ q1 r1 r2 b1
  · rw [h1] at h2; cases h2
  · rw [h1] at h2; cases h2
  · obtain ⟨n, b, hn⟩ := hL.total _ _ _ _ _ q1 r1 r2
    cases b with
    | true => exact ⟨n, hn⟩
    | false =>
      cases veq_unique (hJ1 _ _ _ _ _ h1 r1 l1 l1) (hJ2 _ _ _ _ _ _ _ n q1 h1 r1 r2 l1 l2 hn)

/-- The class function maps the lowered construction of a value to the lowering of its class. -/
theorem absC_built {s : Id} {tps : List Ty} {a t w : Value}
    (ha : HasS O Ps F Rep (.adt s tps) a) (la : BuiltQ Ps RK K ch RS J a t)
    (lw : LowQ Ps RK K ch RS J a w) : Veq O P (absC O Ps F Rep RK K ch RS J s tps t) w true := by
  obtain ⟨b, hb, lb, lv⟩ := Classical.epsilon_spec (p := fun w =>
    ∃ a, HasS O Ps F Rep (.adt s tps) a ∧ BuiltQ Ps RK K ch RS J a t ∧ LowQ Ps RK K ch RS J a w)
    ⟨w, a, ha, la, lw⟩
  obtain ⟨r, h1, h2⟩ := keepsEq_lowQ' hO hne hRK hK hL hch hRS hcongr hJ1 hJ2 _ _ _ _ _ _ hb ha lv lw
  cases veq_unique h1 (built_eq hO hne hRK hK hL hch hRS hcongr hJ1 hJ2 hb ha lb la)
  exact h2

/-- The lowering of a class is its own class, which is how the solver reads a free value. -/
theorem absC_low {s : Id} {tps : List Ty} {a w : Value} (ha : HasS O Ps F Rep (.adt s tps) a)
    (lw : LowQ Ps RK K ch RS J a w) : Veq O P (absC O Ps F Rep RK K ch RS J s tps w) w true := by
  obtain ⟨hm, he⟩ := hch.mem _ _ _ ha
  have e : ch (ch a) = ch a := (hch.eq _ _ _ _ ha hm he).symm
  refine absC_built hO hne hRK hK hL hch hRS hcongr hJ1 hJ2 hm (lowQ_built.1 lw) ?_
  rw [lowQ_built, e]; exact lowQ_built.1 lw

end

end Inox.Quotient
