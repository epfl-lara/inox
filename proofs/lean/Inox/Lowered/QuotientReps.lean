/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Lowered.Representatives
public import Inox.Quotient.Chosen
import all Inox.Semantics

@[expose] public section

/-!
# The representatives that the lowering of quotients chooses

A value of a quotient is lowered as the least member of its class (`Inox.Quotient.least`), whose
fields are `chosenRep`. Where the equivalences of the quotients of the input are equivalences on the
representations of their values, and hold of representations that are equal, these are representatives
as the lowering needs them (`repsOk_chosen`), so it keeps the comparisons of values
(`keepsEq_reps`).
-/

namespace Inox.Lowered

open Inox.Semantics
open Inox.Encoded (IsPrim)
open Inox.Quotient (Ev Veq Shape HasS Laws ctorSort least least_spec choice_least hasS_adt_unique
  Lows LowQ)

/-- The constructors of the datatypes of `E` are at the type arguments `D` of these, and have fields
of primitive values and of datatypes of `E`. -/
def BaseOk (T : Id → List Ty → Option (Id × List LK)) (E : Id → Bool) (D : Id → List Ty) : Prop :=
  ∀ c s tps ks, T c tps = some (s, ks) → E s = true → ks.all (eqKind E) = true ∧ D s = tps

/-- The datatypes of `E`, which have the quotients (`quot`), as sorts of `Ps`: the constructors of the
instance `s` are of the sort `σ s`, and a quotient has one constructor, of one field, and an
equivalence of its own. -/
structure QuotKinds (Ps : Program) (T : Id → List Ty → Option (Id × List LK)) (E : Id → Bool)
    (D : Id → List Ty) (σ : Id → Id) : Prop where
  eqOk : BaseOk T E D
  sort : ∀ {c s : Id} {tps : List Ty} {ks : List LK}, T c tps = some (s, ks) →
    ctorSort Ps c = some (σ s)
  one : ∀ {c f s : Id} {tps : List Ty} {ks : List LK}, sort_equality Ps c = some f →
    T c tps = some (s, ks) → ks.length = 1
  quot : ∀ {c f s : Id} {tps : List Ty} {ks : List LK}, sort_equality Ps c = some f →
    T c tps = some (s, ks) → E s = true
  inj : ∀ {c d f : Id}, sort_equality Ps c = some f → sort_equality Ps d = some f → c = d

/-- The shape of the values of a kind whose equality is kept. -/
def kShape (σ : Id → Id) (D : Id → List Ty) : LK → Shape
  | .int => .base .int
  | .bool => .base .bool
  | .real => .base .real
  | .str => .base .str
  | .bv s w => .base (.bv s w)
  | .data s => .adt (σ s) (D s)
  | _ => .base .none

/-- The values of the datatypes whose equality is kept have the shapes of their sorts, for the
fields `F` of the constructors and the representations `Rep` of the quotients (`shape`), and the
constructions of these representations are of the kinds of the quotients (`mem`): the chosen members
of the classes are chosen among these, and the lowering reads values of the kinds. -/
structure RepKinds (O : Oracle) (Ps : Program) (T : Id → List Ty → Option (Id × List LK)) (Cd : Vals)
    (E : Id → Bool) (D : Id → List Ty) (σ : Id → Id) (F : Id → List Ty → Option (List Shape))
    (Rep : Id → List Ty → Value → Prop) : Prop where
  shape : ∀ {s : Id} {v : Value}, E s = true → Has T Cd (.data s) v →
    HasS O Ps F Rep (.adt (σ s) (D s)) v
  mem : ∀ {c f s : Id} {tps : List Ty} {ks : List LK} {x : Value}, sort_equality Ps c = some f →
    T c tps = some (s, ks) → E s = true → Rep f tps x → Has T Cd (.data s) (.ADTV c tps [x])

section
variable {O : Oracle} {Ps P : Program} {T : Id → List Ty → Option (Id × List LK)} {Cd : Vals}
  {E : Id → Bool} {D : Id → List Ty} {σ : Id → Id}
  {F : Id → List Ty → Option (List Shape)}
  {Rep : Id → List Ty → Value → Prop}

/-- A value of a kind whose equality is kept has the shape of the kind. -/
theorem RepKinds.hasS (hS : RepKinds O Ps T Cd E D σ F Rep) {k : LK} {v : Value}
    (hk : eqKind E k = true) (h : Has T Cd k v) : HasS O Ps F Rep (kShape σ D k) v := by
  cases h with
  | data hc h hd => exact hS.shape hk (.data hc h hd)
  | int | bool | real | str | bv => exact .base rfl
  | _ => simp [eqKind] at hk

theorem has_tuple_length : ∀ {vs : List Value} {ks : List LK},
    Has T Cd (.tuple ks) (.TupleV vs) → vs.length = ks.length
  | _, _, .tupleNil => rfl
  | _, _, .tupleCons _ h => by simp [has_tuple_length h]

variable (O Ps F Rep) in
open Classical in
/-- The fields that the lowering reads of a construction: of a value of a quotient, those of the least
member of its class. A construction that isn't of the shape of the quotient has no class, and is read
as it is. -/
noncomputable def chosenRep (c : Id) (tps : List Ty) (vs : List Value) : List Value :=
  if sort_equality Ps c ≠ none ∧ ∃ s args, HasS O Ps F Rep (.adt s args) (.ADTV c tps vs) then
    match least O Ps F Rep (.ADTV c tps vs) with
    | .ADTV _ _ ws => ws
    | _ => vs
  else vs

theorem chosenRep_own {c : Id} (h : sort_equality Ps c = none) (tps : List Ty) (vs : List Value) :
    chosenRep O Ps F Rep c tps vs = vs := by
  rw [chosenRep, ite_eq_right fun h' => h'.1 h]

/-- A value of a quotient is read as it is, or as a construction of a representation of the
quotient that isn't larger. -/
theorem chosenRep_spec (hO : O.Sound) (hL : Laws O Ps Rep)
    (hinj : ∀ {c d f : Id}, sort_equality Ps c = some f → sort_equality Ps d = some f → c = d)
    (c : Id) (tps : List Ty) (vs : List Value) : chosenRep O Ps F Rep c tps vs = vs ∨
      ∃ f y, sort_equality Ps c = some f ∧ Rep f tps y ∧ chosenRep O Ps F Rep c tps vs = [y] ∧
        sizeOf (Value.ADTV c tps [y]) ≤ sizeOf (Value.ADTV c tps vs) := by
  by_cases h : sort_equality Ps c ≠ none ∧ ∃ s args, HasS O Ps F Rep (.adt s args) (.ADTV c tps vs)
  swap
  · exact .inl (by rw [chosenRep, ite_eq_right h])
  rw [chosenRep, ite_eq_left h]
  obtain ⟨hc, s, args, h0⟩ := h
  obtain ⟨s', tps', h1, h2, -, h4⟩ := least_spec hO hL h0
  obtain ⟨rfl, rfl⟩ := hasS_adt_unique h0 h1
  have hle := h4 _ h0 (Inox.Quotient.veq_refl hO hL h0)
  obtain ⟨hs, rfl⟩ : Inox.Quotient.ctorSort Ps c = some s ∧ args = tps := by
    cases h0 <;> exact ⟨by assumption, rfl⟩
  generalize least O Ps F Rep (.ADTV c args vs) = l at h2 hle ⊢
  cases h2 with
  | adt k1 k2 => exact absurd ((Inox.Quotient.sort_equality_same k1 hs).symm.trans k2) hc
  | quot k1 k2 k3 =>
    have hf := (Inox.Quotient.sort_equality_same k1 hs).symm.trans k2
    cases hinj k2 hf
    exact .inr ⟨_, _, hf, k3, rfl, hle⟩

/-- The chosen member of the class of a value of a quotient is a construction of a representation of
the kind of the quotient, which isn't larger. -/
theorem chosen_spec (hO : O.Sound) (hQ : QuotKinds Ps T E D σ) (hS : RepKinds O Ps T Cd E D σ F Rep)
    (hL : Laws O Ps Rep)
    {c s f : Id} {tps : List Ty} {vs : List Value} (hs : E s = true)
    (hf : sort_equality Ps c = some f) (h : Has T Cd (.data s) (.ADTV c tps vs)) :
    ∃ y, least O Ps F Rep (.ADTV c tps vs) = .ADTV c tps [y] ∧
      chosenRep O Ps F Rep c tps vs = [y] ∧ Has T Cd (.data s) (.ADTV c tps [y]) ∧
        sizeOf (Value.ADTV c tps [y]) ≤ sizeOf (Value.ADTV c tps vs) := by
  have h0 : HasS O Ps F Rep (.adt (σ s) (D s)) (.ADTV c tps vs) := hS.shape hs h
  have hc : ∃ ks, T c tps = some (s, ks) := by cases h with | data hc _ _ => exact ⟨_, hc⟩
  obtain ⟨ks, hc⟩ := hc
  obtain ⟨s', tps', h1, h2, h3, h4⟩ := least_spec hO hL h0
  obtain ⟨rfl, rfl⟩ := hasS_adt_unique h0 h1
  have hle := h4 _ h0 (Inox.Quotient.veq_refl hO hL h0)
  have hdef : chosenRep O Ps F Rep c tps vs =
      match least O Ps F Rep (.ADTV c tps vs) with
      | .ADTV _ _ ws => ws
      | _ => vs := by
    rw [chosenRep, ite_eq_left ⟨by simp [hf], _, _, h0⟩]; rfl
  generalize least O Ps F Rep (.ADTV c tps vs) = l at h2 hle hdef ⊢
  have hD := (hQ.eqOk _ _ _ _ hc hs).2
  have heq := hQ.sort hc
  cases h2 with
  | adt k1 k2 =>
    have := (Inox.Quotient.sort_equality_same k1 heq).trans hf
    rw [k2] at this; cases this
  | @quot _ d g _ y k1 k2 k3 =>
    have hg : g = f := by
      have := (Inox.Quotient.sort_equality_same k1 heq).trans hf
      rw [k2] at this; cases this; rfl
    subst hg
    cases hQ.inj k2 hf
    rw [hD] at k3 hle ⊢
    exact ⟨y, rfl, hdef, hS.mem hf hc hs k3, hle⟩

/-- The representatives of the values of a kind whose equality is kept end: those of the values of
quotients in a chosen member have smaller chosen members. -/
theorem chosen_ends (hO : O.Sound) (hQ : QuotKinds Ps T E D σ)
    (hS : RepKinds O Ps T Cd E D σ F Rep) (hL : Laws O Ps Rep) : ∀ (N : Nat),
      (∀ {k : LK} {v : Value}, sizeOf v < N → eqKind E k = true → Has T Cd k v →
        ∃ w, RepV (chosenRep O Ps F Rep) v w) ∧
      ∀ {ks : List LK} {vs : List Value}, (∀ v ∈ vs, sizeOf v < N) → ks.all (eqKind E) = true →
        Has T Cd (.tuple ks) (.TupleV vs) → ∃ ws, RepVs (chosenRep O Ps F Rep) vs ws := by
  have hlist : ∀ N : Nat, (∀ {k : LK} {v : Value}, sizeOf v < N → eqKind E k = true → Has T Cd k v →
        ∃ w, RepV (chosenRep O Ps F Rep) v w) →
      ∀ {vs : List Value} {ks : List LK}, (∀ v ∈ vs, sizeOf v < N) → ks.all (eqKind E) = true →
        Has T Cd (.tuple ks) (.TupleV vs) → ∃ ws, RepVs (chosenRep O Ps F Rep) vs ws := by
    intro N h1 vs
    induction vs with
    | nil => exact fun _ _ _ => ⟨_, .nil⟩
    | cons v vs ih =>
      intro ks hn hk h
      cases h with
      | tupleCons ha hr =>
        simp only [List.all_cons, Bool.and_eq_true] at hk
        obtain ⟨w, hw⟩ := h1 (hn v (.head _)) hk.1 ha
        obtain ⟨ws, hws⟩ := ih (fun x hx => hn x (.tail _ hx)) hk.2 hr
        exact ⟨_, .cons hw hws⟩
  intro N
  suffices h : ∀ {k : LK} {v : Value}, sizeOf v < N → eqKind E k = true → Has T Cd k v →
      ∃ w, RepV (chosenRep O Ps F Rep) v w from ⟨h, hlist N h⟩
  induction N with
  | zero => exact fun h => absurd h (Nat.not_lt_zero _)
  | succ N ih =>
    intro k v hn hk h
    have hH := h
    cases h with
    | @data s c tps ks vs hc h hd =>
      have hks := (hQ.eqOk _ _ _ _ hc hk).1
      cases he : sort_equality Ps c with
      | none =>
        obtain ⟨ws, hws⟩ := hlist N ih (fun v hv => Nat.lt_of_lt_of_le
          (Inox.Quotient.size_adt (c := c) (tps := tps) hv) (Nat.le_of_lt_succ hn)) hks h
        exact ⟨_, .adt (by rw [chosenRep_own he]; exact hws)⟩
      | some f =>
        obtain ⟨y, -, h2, h3, h4⟩ := chosen_spec hO hQ hS hL hk he hH
        cases h3 with
        | data hc' h' _ =>
        rw [hc] at hc'; cases hc'
        obtain ⟨ws, hws⟩ := hlist N ih (vs := [y]) (fun v hv => Nat.lt_of_lt_of_le
          (Inox.Quotient.size_adt (c := c) (tps := tps) hv)
          (Nat.le_trans h4 (Nat.le_of_lt_succ hn))) hks h'
        exact ⟨_, .adt (by rw [h2]; exact hws)⟩
    | int | bool | real | str | bv => exact ⟨_, .leaf rfl⟩
    | _ => simp [eqKind] at hk

open Classical in
variable (O Ps F Rep) in
/-- The shape of the representations of a quotient. -/
noncomputable def repShape (f : Id) (tps : List Ty) : Option Shape :=
  if h : ∃ S, ∀ x, Rep f tps x → HasS O Ps F Rep S x then some h.choose else none

theorem repShape_spec {f : Id} {tps : List Ty} {S : Shape} {x : Value}
    (h : repShape O Ps F Rep f tps = some S) (hx : Rep f tps x) :
    HasS O Ps F Rep S x := by
  unfold repShape at h
  split at h
  · next h0 => cases h; exact h0.choose_spec x hx
  · cases h

theorem repShape_some (hQ : QuotKinds Ps T E D σ) (hS : RepKinds O Ps T Cd E D σ F Rep)
    {c s f : Id} {tps : List Ty} {ks : List LK} (hf : sort_equality Ps c = some f)
    (hc : T c tps = some (s, ks)) (hs : E s = true) :
    ∃ S, repShape O Ps F Rep f tps = some S := by
  have h0 : ∃ S, ∀ x, Rep f tps x → HasS O Ps F Rep S x := by
    obtain ⟨k, rfl⟩ := List.length_eq_one_iff.mp (hQ.one hf hc)
    have hk := (hQ.eqOk _ _ _ _ hc hs).1
    refine ⟨kShape σ D k, fun y hy => ?_⟩
    have h := hS.mem hf hc hs hy
    cases h with
    | data hc' h _ =>
    rw [hc] at hc'; cases hc'
    cases h with
    | tupleCons h _ => exact hS.hasS (by simpa using hk) h
  exact ⟨_, by rw [repShape, dite_eq_left h0]⟩

/-- The lowering of the values of a shape by their representatives, with the names of the
constructors. -/
abbrev LowsK (O : Oracle) (Ps : Program) (F : Id → List Ty → Option (List Shape))
    (Rep : Id → List Ty → Value → Prop) : Value → Value → Prop :=
  Lows Ps some (LowQ Ps some (least O Ps F Rep) (repShape O Ps F Rep) fun _ _ => False)

mutual
/-- A value with its representatives is its lowering to the least members of the classes. -/
theorem lows_of_repV (hO : O.Sound) (hQ : QuotKinds Ps T E D σ)
    (hS : RepKinds O Ps T Cd E D σ F Rep) (hL : Laws O Ps Rep) :
    ∀ {v w : Value} {k : LK}, RepV (chosenRep O Ps F Rep) v w → eqKind E k = true →
      Has T Cd k v → LowsK O Ps F Rep v w
  | _, _, _, .leaf hl, hk, h => by
    cases h with
    | data _ _ _ => simp [isLeaf] at hl
    | int | bool | real | str | bv => exact .base rfl
    | _ => simp [eqKind] at hk
  | _, _, _, .tuple _, hk, h => by cases h <;> simp [eqKind] at hk
  | _, _, _, .set _, hk, h => by cases h <;> simp [eqKind] at hk
  | _, _, _, .map _ _, hk, h => by cases h <;> simp [eqKind] at hk
  | _, _, _, .adt (c := c) (tps := tps) hs, hk, h => by
    have hH := h
    cases h with
    | @data s _ _ ks vs hc h hd =>
      have hks := (hQ.eqOk _ _ _ _ hc hk).1
      cases he : sort_equality Ps c with
      | none =>
        obtain ⟨ps, h1, h2, h3⟩ := lows_of_repVs hO hQ hS hL hs hks (by rw [chosenRep_own he]; exact h)
        rw [chosenRep_own he] at h1
        subst h1 h2
        exact .adt he rfl h3
      | some f =>
        obtain ⟨x, rfl⟩ := List.length_eq_one_iff.mp ((has_tuple_length h).trans (hQ.one he hc))
        obtain ⟨y, e1, e2, e3, -⟩ := chosen_spec hO hQ hS hL hk he hH
        obtain ⟨S, hr⟩ := repShape_some hQ hS he hc hk
        have h3 := e3
        cases h3 with
        | data hc' h' _ =>
        rw [hc] at hc'; cases hc'
        obtain ⟨ps, h1, h2, h3⟩ := lows_of_repVs hO hQ hS hL hs hks (by rw [e2]; exact h')
        rw [e2] at h1
        match ps, h1 with
        | [p], h1 =>
        simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at h1
        subst h1 h2
        exact .quot he (.shape e1 rfl he hr (h3 p (.head _)))
    | _ => simp [eqKind] at *
theorem lows_of_repVs (hO : O.Sound) (hQ : QuotKinds Ps T E D σ)
    (hS : RepKinds O Ps T Cd E D σ F Rep) (hL : Laws O Ps Rep) :
    ∀ {vs ws : List Value} {ks : List LK}, RepVs (chosenRep O Ps F Rep) vs ws →
      ks.all (eqKind E) = true → Has T Cd (.tuple ks) (.TupleV vs) →
        ∃ ps : List (Value × Value), ps.map (·.1) = vs ∧ ws = ps.map (·.2) ∧
          ∀ p ∈ ps, LowsK O Ps F Rep p.1 p.2
  | _, _, _, .nil, _, _ => ⟨[], rfl, rfl, fun _ h => by cases h⟩
  | _, _, _, .cons (v := v) (w := w) hv hs, hk, h => by
    cases h with
    | tupleCons ha hr =>
      simp only [List.all_cons, Bool.and_eq_true] at hk
      obtain ⟨ps, rfl, rfl, h3⟩ := lows_of_repVs hO hQ hS hL hs hk.2 hr
      refine ⟨(v, w) :: ps, rfl, rfl, fun p hp => ?_⟩
      rcases List.mem_cons.mp hp with rfl | hp
      · exact lows_of_repV hO hQ hS hL hv hk.1 ha
      · exact h3 p hp
end

/-- The input compares two values of a kind of `E` with enough fuel, and a program without
equalities of its own gives the same answer for their representatives, where the equivalences of the
input are equivalences of the representations (`hL`), and hold of equal ones (`hcongr`). -/
theorem cmp_chosen (hO : O.Sound) (hQ : QuotKinds Ps T E D σ)
    (hS : RepKinds O Ps T Cd E D σ F Rep) (hL : Laws O Ps Rep)
    (hcongr : ∀ c f tps x y, sort_equality Ps c = some f → Rep f tps x →
      Rep f tps y → Veq O Ps x y true →
        ∃ n, call O Ps false n f tps [] [x, y] = .Ok (.BoolV true))
    (hne : ∀ c, sort_equality P c = none) {k : LK} {a b x y : Value} (hk : eqKind E k = true)
    (ha : Has T Cd k a) (hb : Has T Cd k b) (hx : RepV (chosenRep O Ps F Rep) a x)
    (hy : RepV (chosenRep O Ps F Rep) b y) :
    ∃ q, Ev (fun n => O.value_eq Ps n a b) q ∧ ∀ n, O.value_eq P n x y = .Ok q := by
  have hkeep := Inox.Quotient.keepsEq_lowQ' (K := some) (P := P) (J := fun _ _ => False)
    (RS := repShape O Ps F Rep) hO hne (fun c d c' h1 h2 => by cases h1; cases h2; rfl) hL
    (choice_least hO hL) (fun f tps S x h hx => repShape_spec h hx) hcongr
    (fun _ _ _ _ _ _ _ h => h.elim) (fun _ _ _ _ _ _ _ _ _ _ _ _ h => h.elim)
  obtain ⟨q, h1, N, hN⟩ := Inox.Quotient.lows_veq hO.toSoundRest hne
    (fun c d c' h1 h2 => by cases h1; cases h2; rfl) hkeep
    (hS.hasS hk ha) (hS.hasS hk hb) (lows_of_repV hO hQ hS hL hx hk ha)
    (lows_of_repV hO hQ hS hL hy hk hb)
  exact ⟨q, h1, fun n => by
    rw [Inox.Bridge.value_eq_fuel hO hne n N]; exact hN N (Int.le_refl _)⟩

/-- The least members of the classes are representatives as the lowering needs them, where the
equivalences of the input are equivalences of the representations (`hL`), and hold of equal ones
(`hcongr`). -/
theorem repsOk_chosen (hO : O.Sound) (hQ : QuotKinds Ps T E D σ)
    (hS : RepKinds O Ps T Cd E D σ F Rep) (hL : Laws O Ps Rep)
    (hcongr : ∀ c f tps x y, sort_equality Ps c = some f → Rep f tps x →
      Rep f tps y → Veq O Ps x y true →
        ∃ n, call O Ps false n f tps [] [x, y] = .Ok (.BoolV true))
    (hne : ∀ c, sort_equality P c = none)
    (hcl : ∀ {g : Id} {v : Value}, Cd g v → ∃ ps b env, v = .ClosureV ps b env) :
    RepsOk O Ps P T Cd (chosenRep O Ps F Rep) where
  own h tps vs := chosenRep_own h tps vs
  has {c s tps ks vs} hq hc h := by
    obtain ⟨f, he⟩ := Option.ne_none_iff_exists'.mp hq
    obtain ⟨y, -, e2, e3, -⟩ := chosen_spec hO hQ hS hL (hQ.quot he hc) he h
    rw [e2]
    cases e3 with | data hc' h _ => rw [hc] at hc'; cases hc'; exact h
  eq {c s tps vs b x y n r} hq ha hb hx hy h := by
    obtain ⟨f, he⟩ := Option.ne_none_iff_exists'.mp hq
    have hs : E s = true := by cases ha with | data hc _ _ => exact hQ.quot he hc
    obtain ⟨q, h1, h2⟩ := cmp_chosen (P := P) (k := .data s) hO hQ hS hL hcongr hne hs ha hb hx hy
    cases Inox.Quotient.veq_unique ((Inox.Quotient.veq_iff hO).2 ⟨n, h⟩) h1
    exact h2 n
  clo := hcl

end

end Inox.Lowered
