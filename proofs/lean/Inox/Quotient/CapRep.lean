/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Quotient.RespRep
public import Inox.Quotient.Typed
import all Inox.Semantics

@[expose] public section


/-!
# One member of each class of captured values

Closures of one lambda over two members of a class of a quotient, or over sets and bags of such members, are
different values, though programs that respect the equivalences can't tell them apart. The query has one code
for them. `capRep` chooses one member of the class of a value, of the types that the value has, and
`mapCaps` replaces the values that a closure captures: closures over values of one class (`SameCap`) are
replaced by one closure (`capRep_eq`). Of tuples and constructions, the values that they hold are replaced
(`capDeep`).

The classes are those of `Veq`, among the values of the same shapes (`Good`) for the representations that
`value_eq` compares, of the same erased types, and, as representations of quotients, of one class of each
equivalence.
-/

namespace Inox.Quotient
open Inox.Semantics Inox.Bridge

/-- The equivalence holds of equivalent representations alike. -/
theorem eqvH_ev {O : Oracle} {P : Program} (hR : O.Respects)
    (hqa : Respecting QEquiv.SQ O.answer) {f : Id} {tps : List Ty} {x x' y : Value} (hx : equiv_value x x' = true)
    (h : EqvH O P f tps x y) : EqvH O P f tps x' y := by
  have hv : Equivalent.EVs [x, y] [x', y] := by
    change equiv_values _ _ = true
    simp only [Equivalent.values_cons, hx, Equivalent.eqv_refl, Bool.true_and]
    simp
  rcases h with ⟨n, hn⟩ | h
  · have hc := (Equivalent.eqr_iff _ _).1
      (Equivalent.call_respects (P := P) (gd := false) hR n f tps [] hv)
    obtain ⟨w, hw, he⟩ := hc.ok hn
    have := (Equivalent.eqv_iff _ _).1 he
    simp only [Equivalent.Inv] at this
    subst this
    exact .inl ⟨n, hw⟩
  · exact .inr ((QEquiv.prop_call_iff hR hqa hv).1 h)

/-- The values `v` and `w` have the same shapes and the same erased types, the program finds them equal, and
they are representations of the same values of quotients. -/
def SameCap (O : Oracle) (P : Program) (F : Id → List Ty → Option (List Shape))
    (Rep : Id → List Ty → Value → Prop) (v w : Value) : Prop :=
  (∀ S, Good O P F (BoolRep O P Rep) S v ↔ Good O P F (BoolRep O P Rep) S w) ∧
    (∀ S, Good O P F (BoolRep O P Rep) S v → Veq O P v w true) ∧
      (∀ T, erase T = T → O.has_type P (.Env [] []) v T = O.has_type P (.Env [] []) w T) ∧
        ∀ c f θ, sort_equality P c = some f →
          (Rep f θ v ↔ Rep f θ w) ∧ (Rep f θ v → EqvH O P f θ v w)

/-- A member of the class of `v` by `SameCap`: the same one for all its members (`capRep_eq`). -/
noncomputable def capRep (O : Oracle) (P : Program) (F : Id → List Ty → Option (List Shape))
    (Rep : Id → List Ty → Value → Prop) (v : Value) : Value :=
  Classical.epsilon (SameCap O P F Rep v)

section
variable {O : Oracle} {P : Program} {F : Id → List Ty → Option (List Shape)}
  {Rep : Id → List Ty → Value → Prop}

section
variable (hO : O.Sound) (hL : GLaws O P Rep)
include hO hL

theorem sameCap_refl (v : Value) : SameCap O P F Rep v v :=
  ⟨fun _ => .rfl, fun _ h => veq_refl hO hL.bool h.1, fun _ _ => rfl,
    fun c f θ hc => ⟨.rfl, hL.refl c f θ v hc⟩⟩

theorem sameCap_symm {v w : Value} (h : SameCap O P F Rep v w) : SameCap O P F Rep w v :=
  ⟨fun S => (h.1 S).symm, fun S hw => veq_symm hO hL.bool ((h.1 S).2 hw).1 hw.1 (h.2.1 S ((h.1 S).2 hw)),
    fun T hT => (h.2.2.1 T hT).symm, fun c f θ hc =>
      have h' := h.2.2.2 c f θ hc
      ⟨h'.1.symm, fun hw => hL.symm c f θ v w hc (h'.1.2 hw) hw (h'.2 (h'.1.2 hw))⟩⟩

theorem sameCap_trans {u v w : Value} (h : SameCap O P F Rep u v) (h' : SameCap O P F Rep v w) :
    SameCap O P F Rep u w :=
  ⟨fun S => (h.1 S).trans (h'.1 S), fun S hu =>
    have hv := (h.1 S).1 hu
    veq_trans hO hL.bool hu.1 hv.1 ((h'.1 S).1 hv).1 (h.2.1 S hu) (h'.2.1 S hv),
    fun T hT => (h.2.2.1 T hT).trans (h'.2.2.1 T hT), fun c f θ hc =>
      have h1 := h.2.2.2 c f θ hc
      have h2 := h'.2.2.2 c f θ hc
      ⟨h1.1.trans h2.1, fun hu => hL.trans c f θ u v w hc hu (h1.1.1 hu) (h2.1.1 (h1.1.1 hu)) (h1.2 hu)
        (h2.2 (h1.1.1 hu))⟩⟩

theorem capRep_same (v : Value) : SameCap O P F Rep v (capRep O P F Rep v) :=
  Classical.epsilon_spec (p := SameCap O P F Rep v) ⟨v, sameCap_refl hO hL v⟩

/-- The values of one class have one member that `capRep` chooses. -/
theorem capRep_eq {v w : Value} (h : SameCap O P F Rep v w) :
    capRep O P F Rep v = capRep O P F Rep w := by
  unfold capRep
  congr 1
  funext x
  exact propext ⟨sameCap_trans hO hL (sameCap_symm hO hL h), sameCap_trans hO hL h⟩

/-- The member of the class of a value of a shape is alike. -/
theorem capRep_alike {S : Shape} {v : Value} (h : Good O P F (BoolRep O P Rep) S v) :
    Alike O P F (BoolRep O P Rep) S v (capRep O P F Rep v) :=
  have hs := capRep_same (F := F) hO hL v
  ⟨h, (hs.1 S).1 h, hs.2.1 S h⟩

theorem capRep_typed {v : Value} {T : Ty} (hT : erase T = T) :
    O.has_type P (.Env [] []) (capRep O P F Rep v) T = O.has_type P (.Env [] []) v T :=
  ((capRep_same (F := F) hO hL v).2.2.1 T hT).symm

end

/-- Equivalent values are of one class, where the representations and the types of equivalent values are
alike. -/
theorem capRep_ev (hR : O.Respects) (hqa : Respecting QEquiv.SQ O.answer) (hs : RespRep P Rep)
    {v w : Value}
    (h : equiv_value v w = true) : capRep O P F Rep v = capRep O P F Rep w := by
  have hT : ∀ {v w : Value} {T : Ty}, equiv_value v w = true →
      O.has_type P (.Env [] []) v T = O.has_type P (.Env [] []) w T := fun {v w T} h => by
    obtain ⟨ps, hp, hd⟩ := Equivalent.refl_type (Equivalent.TEq.self []) Equivalent.Diag.nil T
    exact QEquiv.qe_eq hqa (q := .has_type P _ v T) (q' := .has_type P _ w T)
      (.has_type h ⟨[], [], [], [], [], rfl, rfl, ps, hp, Equivalent.Rel.same hd fun x =>
        Equivalent.lookup_refl [] x fun v _ => Equivalent.eqv_refl v⟩)
  have hsB : RespRep P (BoolRep O P Rep) := ⟨fun h hv => ⟨hs.rep h hv.1, hv.2⟩, fun h => hs.sort h.1⟩
  unfold capRep
  congr 1
  funext x
  have go : ∀ {v w : Value}, equiv_value v w = true → SameCap O P F Rep v x → SameCap O P F Rep w x := by
    intro v w h hv
    have hg : ∀ S, Good O P F (BoolRep O P Rep) S w → Good O P F (BoolRep O P Rep) S v := fun S hw =>
      have h' := Equivalent.eqv_symm h
      ⟨hasS_ev hR hsB hw.1 h', pos_ev hR hw.2 h'⟩
    have hg' : ∀ S, Good O P F (BoolRep O P Rep) S v → Good O P F (BoolRep O P Rep) S w := fun S hw =>
      ⟨hasS_ev hR hsB hw.1 h, pos_ev hR hw.2 h⟩
    exact ⟨fun S => ⟨fun hw => (hv.1 S).1 (hg S hw), fun hx => hg' S ((hv.1 S).2 hx)⟩,
      fun S hw => (veq_ev hR h).1 (hv.2.1 S (hg S hw)), fun T hT' => (hT h).symm.trans (hv.2.2.1 T hT'),
      fun c f θ hc =>
        have h' := hv.2.2.2 c f θ hc
        ⟨⟨fun hw => h'.1.1 (hs.rep (Equivalent.eqv_symm h) hw), fun hx => hs.rep h (h'.1.2 hx)⟩,
          fun hw => eqvH_ev hR hqa h (h'.2 (hs.rep (Equivalent.eqv_symm h) hw))⟩⟩
  exact propext ⟨go h, go (Equivalent.eqv_symm h)⟩

end

/-! ## The values that closures capture -/

/-- The value of the binding is replaced by the one that `r` gives. -/
def mapBind (r : Value → Value) : Binding → Binding
  | .Binding x v => .Binding x (r v)

theorem lookup_mapBind {r : Value → Value} {x : Id} : ∀ {vs : List Binding},
    lookup_var (vs.map (mapBind r)) x = match lookup_var vs x with
      | .Ok v => .Ok (r v)
      | .Stuck => .Stuck
      | .OutOfFuel => .OutOfFuel
  | [] => by simp [lookup_var]
  | .Binding y v :: vs => by
    simp only [List.map_cons, mapBind, lookup_var]
    split
    · rfl
    · exact lookup_mapBind

/-- The closure where the values that it captures are replaced by those that `r` gives. -/
def mapCaps (r : Value → Value) : Value → Value
  | .ClosureV ps b (.Env tys vs) => .ClosureV ps b (.Env tys (vs.map (mapBind r)))
  | v => v

theorem mapCaps_id (v : Value) : mapCaps (fun w => w) v = v := by
  cases v with
  | ClosureV ps b e =>
    obtain ⟨tys, vs⟩ := e
    have : mapBind (fun w => w) = id := funext fun b => by cases b; rfl
    simp [mapCaps, this]
  | _ => rfl

/-- The member that closures capture in place of the value `v`, by the choice `ch`, which gives it as the
member of the tuple of `v` alone. Those of values of quotients are chosen on their own by `ch`: they are the
ones that are read, which may have other types. -/
def capOf (ch : Value → Value) (v : Value) : Value :=
  match ch (.TupleV [v]) with
  | .TupleV [w] => w
  | _ => v

/-- The choice that `e` makes, and `c` for the values that closures capture (`capOf`). -/
def withCaps (c e : Value → Value) : Value → Value
  | .TupleV [v] => .TupleV [c v]
  | a => e a

theorem withCaps_adt {c e : Value → Value} (k : Id) (tps : List Ty) (vs : List Value) :
    withCaps c e (.ADTV k tps vs) = e (.ADTV k tps vs) := rfl

theorem capOf_with {ch c : Value → Value} (h : ∀ v, ch (.TupleV [v]) = .TupleV [c v]) (v : Value) :
    capOf ch v = c v := by simp only [capOf, h]

theorem withCaps_ev {c e : Value → Value} {a b : Value} (h : equiv_value a b = true)
    (hc : ∀ {v w}, equiv_value v w = true → c v = c w) (he : e a = e b) :
    withCaps c e a = withCaps c e b := by
  have hs := (Equivalent.eqv_iff _ _).1 h
  unfold withCaps
  split
  · next v =>
    obtain ⟨ws, rfl, hw⟩ := hs
    match ws, hw with
    | [w], hw =>
      simp only [Equivalent.values_cons, Bool.and_eq_true] at hw
      simp only [hc hw.1]
    | [], hw => simp at hw
    | _ :: _ :: _, hw => simp at hw
  · next ha =>
    split
    · next w =>
      obtain ⟨ws, rfl, hw⟩ := (Equivalent.eqv_iff _ _).1 (Equivalent.eqv_symm h)
      match ws, hw with
      | [w], _ => exact absurd rfl (ha w)
      | [], hw => simp at hw
      | _ :: _ :: _, hw => simp at hw
    · exact he

/-- The scalar types, but for characters, whose sets closures capture as they are. -/
def scalarT : Ty → Bool
  | .IntegerType | .BooleanType | .RealType | .StringType | .BVType _ _ => true
  | _ => false

/-- Whether the declared type `t` of a field may be the type of `v`, by the constructor of a tuple or a
construction. -/
def headOf (P : Program) : Ty → Value → Bool
  | .TypeParameter _, _ | .RefinementType _ _ _, _ | .SigmaType _ _, _ => true
  | .TupleType _, .TupleV _ => true
  | .ADTType s _, .ADTV c _ _ => ctorSort P c == some s
  | _, .TupleV _ | _, .ADTV _ _ _ => false
  | _, _ => true

/-- Whether `v` may be a representation of a quotient of the program, by the declared types of these. -/
def mayRep (P : Program) (v : Value) : Bool :=
  (ctors P).any fun | .Constructor c _ fs => (sort_equality P c).isSome && (param_types fs).any (headOf P · v)

/-- The sort of the constructor has no invariant. -/
def noInvCtor (P : Program) (c : Id) : Bool :=
  match lookup_ctor (ctors P) c with
  | .Ok (.Constructor _ s _) => match lookup_sort (sorts P) s with
    | .Ok (.Sort _ _ inv _) => inv.isNone
    | _ => false
  | _ => false

/-- A value of a constructor of a sort without an invariant asks nothing of the values that it holds. -/
theorem valid_noInv {O : Oracle} {P : Program} {c : Id} {θ : List Ty} {xs : List Value} (h : noInvCtor P c = true) :
    Valid O P c θ xs := .inv fun k s fs n ys inv eq hc hs => by
  simp [noInvCtor, hc, hs] at h

/-- Values of the type may hold values of quotients, or bags. -/
inductive HoldsQ (P : Program) : Ty → Prop where
  | quot {c s : Id} {θ : List Ty} : ctorSort P c = some s → (sort_equality P c).isSome = true →
      HoldsQ P (.ADTType s θ)
  | field {c s : Id} {θ ts : List Ty} {t : Ty} : ctorSort P c = some s → fieldTys P c θ = some ts → t ∈ ts →
      HoldsQ P t → HoldsQ P (.ADTType s θ)
  | tuple {ts : List Ty} {t : Ty} : t ∈ ts → HoldsQ P t → HoldsQ P (.TupleType ts)
  | set {t : Ty} : HoldsQ P t → HoldsQ P (.SetType t)
  | bag {t : Ty} : HoldsQ P (.BagType t)
  | key {t u : Ty} : HoldsQ P t → HoldsQ P (.MapType t u)
  | val {t u : Ty} : HoldsQ P u → HoldsQ P (.MapType t u)

open Classical in
mutual
/-- The values that closures capture as members of their classes: sets, but for those of scalars, bags, values
of quotients, tuples of such values, and constructions whose type holds such values. -/
noncomputable def isCap (P : Program) : Value → Bool
  | .SetV b _ => !scalarT (erase b)
  | .BagV _ _ => true
  | .ADTV c θ _ => (sort_equality P c).isSome ||
      noInvCtor P c && decide (∃ s, ctorSort P c = some s ∧ HoldsQ P (.ADTType s θ))
  | .TupleV vs => isCaps P vs
  | _ => false
/-- `isCap` of some value. -/
noncomputable def isCaps (P : Program) : List Value → Bool
  | [] => false
  | v :: vs => isCap P v || isCaps P vs
end

mutual
/-- The value where `r` replaces the sets, the bags and the values of quotients, also those that tuples and
constructions of `noInvCtor` hold, but for those that may be representations of quotients themselves. -/
def capDeep (P : Program) (r : Value → Value) : Value → Value
  | .SetV b xs => r (.SetV b xs)
  | .BagV b xs => r (.BagV b xs)
  | .ADTV c θ vs => if (sort_equality P c).isSome then r (.ADTV c θ vs) else
      if noInvCtor P c && !mayRep P (.ADTV c θ vs) then .ADTV c θ (capDeeps P r vs) else .ADTV c θ vs
  | .TupleV vs => if mayRep P (.TupleV vs) then .TupleV vs else .TupleV (capDeeps P r vs)
  | v => v
/-- `capDeep` of each value. -/
def capDeeps (P : Program) (r : Value → Value) : List Value → List Value
  | [] => []
  | v :: vs => capDeep P r v :: capDeeps P r vs
end

theorem capDeeps_eq {P : Program} {r : Value → Value} : ∀ vs, capDeeps P r vs = vs.map (capDeep P r)
  | [] => rfl
  | v :: vs => by simp only [capDeeps, List.map_cons, capDeeps_eq vs]

theorem isCaps_eq {P : Program} : ∀ vs, isCaps P vs = vs.any (isCap P)
  | [] => rfl
  | v :: vs => by simp only [isCaps, List.any_cons, isCaps_eq vs]

/-- What closures capture in place of the value `v`: the members of the classes of the values that it holds
(`capOf`), where `v` is of `isCap`. -/
noncomputable def capMem (P : Program) (ch : Value → Value) (v : Value) : Value :=
  if isCap P v then capDeep P (capOf ch) v else v

theorem mayRep_tuple {P : Program} (vs ws : List Value) : mayRep P (.TupleV vs) = mayRep P (.TupleV ws) := by
  have h : (fun t => headOf P t (.TupleV vs)) = fun t => headOf P t (.TupleV ws) := funext fun t => by
    cases t <;> rfl
  simp only [mayRep, h]

theorem mayRep_adt {P : Program} {c : Id} (θ θ' : List Ty) (vs ws : List Value) :
    mayRep P (.ADTV c θ vs) = mayRep P (.ADTV c θ' ws) := by
  have h : (fun t => headOf P t (.ADTV c θ vs)) = fun t => headOf P t (.ADTV c θ' ws) := funext fun t => by
    cases t <;> rfl
  simp only [mayRep, h]

mutual
theorem isCap_ev {P : Program} : ∀ {v w : Value}, equiv_value v w = true → isCap P v = isCap P w
  | .TupleV vs, w, h => by
    obtain ⟨ws, rfl, hw⟩ := (Equivalent.eqv_iff _ _).1 h
    simp only [isCap]; exact isCaps_ev hw
  | .SetV b xs, w, h => by
    obtain ⟨_, _, rfl, he, _⟩ := (Equivalent.eqv_iff _ _).1 h; simp only [isCap, he]
  | .BagV _ _, w, h => by obtain ⟨_, _, rfl, _⟩ := (Equivalent.eqv_iff _ _).1 h; simp only [isCap]
  | .ADTV _ _ _, w, h => by obtain ⟨_, rfl, _⟩ := (Equivalent.eqv_iff _ _).1 h; simp only [isCap]
  | .MapV _ _ _ _, w, h => by obtain ⟨_, _, _, _, rfl, _⟩ := (Equivalent.eqv_iff _ _).1 h; simp only [isCap]
  | .ClosureV ps b (.Env _ _), w, h => by
    obtain ⟨_, _, _, _, _, rfl, _⟩ := (Equivalent.eqv_iff _ _).1 h; simp only [isCap]
  | .PropV t (.Env _ _), w, h => by obtain ⟨_, _, _, _, rfl, _⟩ := (Equivalent.eqv_iff _ _).1 h; simp only [isCap]
  | .IntV _, _, h | .BoolV _, _, h | .UnitV, _, h | .CharV _, _, h | .RealV _ _, _, h | .StringV _, _, h
  | .BVV _ _ _, _, h | .FPV _ _ _, _, h | .RoundingModeV _, _, h | .GenericV _ _, _, h => by
    cases (Equivalent.eqv_iff _ _).1 h; rfl
theorem isCaps_ev {P : Program} : ∀ {vs ws : List Value}, equiv_values vs ws = true → isCaps P vs = isCaps P ws
  | [], [], _ => rfl
  | [], _ :: _, h | _ :: _, [], h => by simp at h
  | v :: vs, w :: ws, h => by
    simp only [Equivalent.values_cons, Bool.and_eq_true] at h
    simp only [isCaps, isCap_ev h.1, isCaps_ev h.2]
end

mutual
/-- Equivalent values stay so where equivalent ones replace those that they hold. -/
theorem capDeep_ev {P : Program} {r : Value → Value}
    (hr : ∀ {v w}, equiv_value v w = true → equiv_value (r v) (r w) = true) :
    ∀ {v w : Value}, equiv_value v w = true → equiv_value (capDeep P r v) (capDeep P r w) = true
  | .TupleV vs, w, h => by
    obtain ⟨ws, rfl, hw⟩ := (Equivalent.eqv_iff _ _).1 h
    simp only [capDeep, mayRep_tuple ws vs]
    split
    · exact h
    · exact (Equivalent.eqv_iff _ _).2 ⟨_, rfl, capDeeps_ev hr hw⟩
  | .SetV b xs, w, h => by
    have h' := hr h
    obtain ⟨_, _, rfl, he, _⟩ := (Equivalent.eqv_iff _ _).1 h; simpa only [capDeep] using h'
  | .BagV _ _, w, h => by
    have h' := hr h
    obtain ⟨_, _, rfl, _⟩ := (Equivalent.eqv_iff _ _).1 h; simpa only [capDeep] using h'
  | .ADTV c θ vs, w, h => by
    have h' := hr h
    obtain ⟨ws, rfl, hw⟩ := (Equivalent.eqv_iff _ _).1 h
    simp only [capDeep, mayRep_adt θ θ ws vs]
    split
    · exact h'
    · split
      · exact (Equivalent.eqv_iff _ _).2 ⟨_, rfl, capDeeps_ev hr hw⟩
      · exact h
  | .MapV _ _ _ _, w, h => by
    have h' := h
    obtain ⟨_, _, _, _, rfl, _⟩ := (Equivalent.eqv_iff _ _).1 h; simpa only [capDeep] using h'
  | .ClosureV ps b (.Env _ _), w, h => by
    have h' := h
    obtain ⟨_, _, _, _, _, rfl, _⟩ := (Equivalent.eqv_iff _ _).1 h; simpa only [capDeep] using h'
  | .PropV t (.Env _ _), w, h => by
    have h' := h
    obtain ⟨_, _, _, _, rfl, _⟩ := (Equivalent.eqv_iff _ _).1 h; simpa only [capDeep] using h'
  | .IntV _, _, h | .BoolV _, _, h | .UnitV, _, h | .CharV _, _, h | .RealV _ _, _, h | .StringV _, _, h
  | .BVV _ _ _, _, h | .FPV _ _ _, _, h | .RoundingModeV _, _, h | .GenericV _ _, _, h => by
    cases (Equivalent.eqv_iff _ _).1 h; exact h
theorem capDeeps_ev {P : Program} {r : Value → Value}
    (hr : ∀ {v w}, equiv_value v w = true → equiv_value (r v) (r w) = true) :
    ∀ {vs ws : List Value}, equiv_values vs ws = true → equiv_values (capDeeps P r vs) (capDeeps P r ws) = true
  | [], [], h => h
  | [], _ :: _, h | _ :: _, [], h => by simp at h
  | v :: vs, w :: ws, h => by
    simp only [Equivalent.values_cons, Bool.and_eq_true] at h
    simp only [capDeeps, Equivalent.values_cons, Bool.and_eq_true]
    exact ⟨capDeep_ev hr h.1, capDeeps_ev hr h.2⟩
end

/-- Equivalent closures whose values are replaced by equivalent ones are equivalent. -/
theorem mapCaps_ev {r : Value → Value} (hr : ∀ {v w}, equiv_value v w = true → equiv_value (r v) (r w) = true)
    {v w : Value} (h : equiv_value v w = true) : equiv_value (mapCaps r v) (mapCaps r w) = true := by
  cases v with
  | ClosureV ps b e =>
    obtain ⟨tys, vs⟩ := e
    obtain ⟨qs, c, tys2, us, pairs, rfl, hp, hc⟩ := (Equivalent.eqv_iff _ _).1 h
    refine (Equivalent.eqv_iff _ _).2 ⟨qs, c, tys2, _, pairs, rfl, hp, ?_⟩
    refine (Equivalent.captures_iff _ _ _).2 fun x y hm => ?_
    have h' := (Equivalent.captures_iff _ _ _).1 hc x y hm
    simp only [Equivalent.lookup_eq, lookup_mapBind] at h' ⊢
    revert h'
    cases lookup_var vs x <;> cases lookup_var us y <;> simp [Equivalent.lk]
    exact hr
  | PropV t e => cases e; obtain ⟨_, _, _, _, rfl, _⟩ := (Equivalent.eqv_iff _ _).1 h; exact h
  | _ =>
    have hw : mapCaps r w = w := by
      cases w with
      | ClosureV qs c e => have := (Equivalent.eqv_iff _ _).1 h; simp [Equivalent.Inv] at this
      | _ => rfl
    rw [hw]; exact h

end Inox.Quotient
