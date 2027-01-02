/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Quotient.Chosen
public import Inox.Quotient.LoweringX
import all Inox.Semantics

@[expose] public section


/-!
# Chosen members of the classes of quotients whose equivalences may be propositions

`Inox/Quotient/Chosen.lean` lowers a value of a quotient as the chosen member of its class, where the
classes are those of `value_eq`. Here the classes are those of `XEq`, the equality that `ext_equal`
gives, so that the equivalence of a quotient may be a proposition: `ChoiceX` chooses a member of each
class, and the lowering of the values of quotients as their chosen members (`LowQ`) keeps `XEq`
(`keepsEqX_lowQ`), so that every lowering of values of shapes does (`lows_xeq`).

The least members of the classes are such a choice (`choiceX_least`), and with it every value of a
shape is lowered (`lowQX_exists`).
-/

namespace Inox.Quotient
open Inox.Semantics Inox.Bridge

/-- `ch` chooses a member of each class of `XEq` of the values of each quotient. -/
structure ChoiceX (O : Oracle) (P : Program) (F : Id → List Ty → Option (List Shape))
    (Rep : Id → List Ty → Value → Prop) (ch : Value → Value) : Prop where
  mem : ∀ s tps a, HasX O P F Rep (.adt s tps) a →
    HasX O P F Rep (.adt s tps) (ch a) ∧ XEq O P a (ch a)
  eq : ∀ s tps a b, HasX O P F Rep (.adt s tps) a → HasX O P F Rep (.adt s tps) b →
    XEq O P a b → ch a = ch b
  /-- Equivalent values have the same chosen member, where they are representations alike and the
  answers of the oracle are alike on equivalent questions, those of propositions among them. -/
  code : O.Respects → Respecting QEquiv.SQ O.answer → RespRep P Rep → ∀ {a b},
    equiv_value a b = true → ch a = ch b

section
variable {O : Oracle} {Ps P : Program} {F : Id → List Ty → Option (List Shape)}
  {Rep : Id → List Ty → Value → Prop} {RK : Ty → Ty → Prop} {K : Id → Option Id} {ch : Value → Value}
  {RS : Id → List Ty → Option Shape} {J : Value → Value → Prop}

open Classical in
/-- The equality of the lowered program compares lowered values of the quotients as `XEq` compares
the values. The representations without a shape are lowered as `J` relates them: a representation to
equal lowered values, and representations of which the equivalence doesn't hold to different ones. -/
theorem keepsEqX_lowQ (hO : O.Sound) (hne : ∀ c, sort_equality P c = none)
    (hRK : KeysKept Ps P RK) (hK : ∀ c d c', K c = some c' → K d = some c' → c = d) (hL : GLaws O Ps Rep)
    (hch : ChoiceX O Ps F Rep ch)
    (hRS : ∀ f tps T x, RS f tps = some T → Rep f tps x → HasX O Ps F Rep T x)
    (hcongr : ∀ c f tps T x y, sort_equality Ps c = some f → RS f tps = some T → Rep f tps x →
      Rep f tps y → XEq O Ps x y → EqvH O Ps f tps x y)
    (hJ1 : ∀ f tps x x' x'', RS f tps = none → Rep f tps x → J x x' → J x x'' → Veq O P x' x'' true)
    (hJ2 : ∀ c f tps x y x' y', sort_equality Ps c = some f → RS f tps = none → Rep f tps x →
      Rep f tps y → J x x' → J y y' → ¬ EqvH O Ps f tps x y → Veq O P x' y' false) :
    KeepsEqX O Ps P F Rep (LowQ Ps RK K ch RS J) := by
  have key : ∀ N, KeepsEqXBelow O Ps P F Rep (LowQ Ps RK K ch RS J) N := by
    intro N
    induction N with
    | zero => exact fun _ _ _ _ _ _ h => absurd h (Nat.not_lt_zero _)
    | succ N ih =>
      intro s tps a a' b b' sa sb ha hb la lb
      obtain ⟨ma, ea⟩ := hch.mem _ _ _ ha
      obtain ⟨mb, eb⟩ := hch.mem _ _ _ hb
      refine ⟨decide (XEq O Ps a b), ?_, by simp⟩
      -- the chosen members are equal where the values are
      have hab : XEq O Ps a b ↔ XEq O Ps (ch a) (ch b) := by
        constructor
        · intro h
          exact xeq_trans hO hL ma ha mb (xeq_symm hO hL ha ma ea) (xeq_trans hO hL ha hb mb h eb)
        · intro h
          exact xeq_trans hO hL ha ma hb ea (xeq_trans hO hL ma mb hb h (xeq_symm hO hL hb mb eb))
      have inv : ∀ {v : Value} {c f : Id} {ts : List Ty} {x : Value},
          HasX O Ps F Rep (.adt s tps) v → v = .ADTV c ts [x] → sort_equality Ps c = some f →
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
            (x = y → Veq O P x' y' true) ∧ (¬ EqvH O Ps f ts x y → Veq O P x' y' false)) →
          Veq O P (.ADTV c' ts' [x']) (.ADTV d' us' [y']) (decide (XEq O Ps a b)) := by
        intro c d c' d' f g ts us ts' us' x y x' y' e1 e2 k1 k2 q1 q2 h
        obtain ⟨rfl, s1, r1⟩ := inv ma e1 q1
        obtain ⟨rfl, s2, r2⟩ := inv mb e2 q2
        have hfg : g = f := by
          have := (sort_equality_same s1 s2).symm.trans q1; rw [q2] at this; cases this; rfl
        subst hfg
        obtain ⟨t, f'⟩ := h rfl rfl r1 r2
        by_cases hx : XEq O Ps a b
        · rw [decide_eq_true hx]
          have e := hch.eq _ _ _ _ ha hb hx
          rw [e1, e2] at e; cases e
          rw [k1] at k2; cases k2
          exact veq_wrap hO.toSoundRest (hne _) (t rfl)
        · rw [decide_eq_false hx]
          by_cases hcd : c' = d'
          · subst hcd
            refine veq_wrap hO.toSoundRest (hne _) (f' fun hq => hx (hab.2 ?_))
            rw [e1, e2]; exact .quot q1 hq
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
          obtain ⟨r2', a1, a2⟩ := lows_xeq_below hO hL hne hRK hK N ih T x x' y y' zx zy sx sy l1 l2
          refine ⟨fun e => ?_, fun hn => ?_⟩
          · subst e
            cases a2.1 (xeq_refl hO hL sx)
            exact a1
          · cases r2' with
            | false => exact a1
            | true => exact absurd (hcongr _ _ _ _ _ _ q1 h1 r1 r2 (a2.2 rfl)) hn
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
            fun hn => hJ2 _ _ _ _ _ _ _ q1 h1 r1 r2 l1 l2 hn⟩
  exact fun s tps a a' b b' => key (sizeOf a' + sizeOf b' + 1) s tps a a' b b' (by omega) (by omega)

end

/-! ## Equivalent values are of the same shapes and classes -/

section
variable {O : Oracle} {P : Program} {F : Id → List Ty → Option (List Shape)}
  {Rep : Id → List Ty → Value → Prop}

/-- `BoolRep` adds to `Rep` only a condition on the equivalence. -/
theorem RespRep.bool (hs : RespRep P Rep) : RespRep P (BoolRep O P Rep) where
  rep h hx := ⟨hs.rep h hx.1, hx.2⟩
  sort hx := hs.sort hx.1

variable (hR : O.Respects)
include hR

/-- Equivalent values have the same shapes. -/
theorem hasX_ev (hs : RespRep P Rep) {S : Shape} {v w : Value} (h : HasX O P F Rep S v)
    (hw : equiv_value v w = true) : HasX O P F Rep S w := by
  induction h generalizing w with
  | @base k v hk hr =>
    have := (Equivalent.eqv_iff _ _).1 hw
    cases v <;> simp only [baseKind, reduceCtorEq] at hk <;>
      (simp only [Equivalent.Inv] at this; subst this; exact .base hk hr)
  | tuple hl _ ih =>
    obtain ⟨ws, rfl, h⟩ := (Equivalent.eqv_iff _ _).1 hw
    obtain ⟨h1, h2⟩ := values_at h
    refine .tuple (h1.symm.trans hl) fun p hp => ?_
    obtain ⟨i, a, b⟩ := mem_zip_iff.1 hp
    obtain ⟨x, c, e⟩ := h2 i _ a
    exact ih (x, p.2) (mem_zip_iff.2 ⟨i, c, b⟩) e
  | set _ ih =>
    obtain ⟨u, ws, rfl, -, h⟩ := (Equivalent.eqv_iff _ _).1 hw
    refine .set fun y hy => ?_
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hy
    obtain ⟨x, hx, e⟩ := (values_at h).2 i y hi
    exact ih x (List.mem_of_getElem? hx) e
  | bag h =>
    have h' := hasS_ev hR hs.bool h hw
    cases h with
    | bag _ _ =>
      obtain ⟨u, ws, rfl, -⟩ := (Equivalent.eqv_iff _ _).1 hw
      exact .bag h'
  | map h =>
    have h' := hasS_ev hR hs.bool h hw
    cases h with
    | map _ _ _ =>
      obtain ⟨_, _, _, _, rfl, -⟩ := (Equivalent.eqv_iff _ _).1 hw
      exact .map h'
  | adt h0 h1 h2 hl _ ih =>
    obtain ⟨ws, rfl, h⟩ := (Equivalent.eqv_iff _ _).1 hw
    obtain ⟨h3, h4⟩ := values_at h
    refine .adt h0 h1 h2 (h3.symm.trans hl) fun p hp => ?_
    obtain ⟨i, a, b⟩ := mem_zip_iff.1 hp
    obtain ⟨x, c, e⟩ := h4 i _ a
    exact ih (x, p.2) (mem_zip_iff.2 ⟨i, c, b⟩) e
  | quot h0 h1 hx =>
    obtain ⟨ws, rfl, h⟩ := (Equivalent.eqv_iff _ _).1 hw
    match ws, h with
    | [y], h =>
      simp only [Equivalent.values_cons, Bool.and_eq_true] at h
      exact .quot h0 h1 (hs.rep h.1 hx)
    | [], h => simp at h
    | _ :: _ :: _, h => simp at h

variable (hqa : Respecting QEquiv.SQ O.answer)
include hqa

/-- Equivalent values are in the same classes of `XEq`. -/
theorem xeq_ev {a a' b : Value} (h : XEq O P a b) (ha : equiv_value a a' = true) :
    XEq O P a' b := by
  induction h generalizing a' with
  | @base a k hk =>
    have e : a' = a := by
      have := (Equivalent.eqv_iff _ _).1 ha
      cases a <;> simp only [baseKind, reduceCtorEq] at hk <;>
        (simp only [Equivalent.Inv] at this; exact this)
    subst e; exact .base hk
  | tuple hl _ ih =>
    obtain ⟨ws, rfl, h⟩ := (Equivalent.eqv_iff _ _).1 ha
    obtain ⟨h1, h2⟩ := values_at h
    refine .tuple (h1.symm.trans hl) fun p hp => ?_
    obtain ⟨i, a1, b1⟩ := mem_zip_iff.1 hp
    obtain ⟨x, c, e⟩ := h2 i _ a1
    exact ih (x, p.2) (mem_zip_iff.2 ⟨i, c, b1⟩) e
  | adt hc hl _ ih =>
    obtain ⟨ws, rfl, h⟩ := (Equivalent.eqv_iff _ _).1 ha
    obtain ⟨h1, h2⟩ := values_at h
    refine .adt hc (h1.symm.trans hl) fun p hp => ?_
    obtain ⟨i, a1, b1⟩ := mem_zip_iff.1 hp
    obtain ⟨x, c, e⟩ := h2 i _ a1
    exact ih (x, p.2) (mem_zip_iff.2 ⟨i, c, b1⟩) e
  | quot hc e =>
    obtain ⟨ws, rfl, h⟩ := (Equivalent.eqv_iff _ _).1 ha
    match ws, h with
    | [x'], h =>
      simp only [Equivalent.values_cons, Bool.and_eq_true] at h
      exact .quot hc (eqvH_ev hR hqa h.1 e)
    | [], h => simp at h
    | _ :: _ :: _, h => simp at h
  | @set B B' xs ys R _ h1 h2 ih =>
    obtain ⟨u, ws, rfl, -, h⟩ := (Equivalent.eqv_iff _ _).1 ha
    obtain ⟨hl, hat⟩ := values_at h
    refine .set (fun x' y => y ∈ ys ∧ ∃ x, equiv_value x x' = true ∧ R x y)
      (fun x' y ⟨_, x, e, r⟩ => ih x y r e) (fun x' hx' => ?_) (fun y hy => ?_)
    · obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hx'
      obtain ⟨x, hx, e⟩ := hat i x' hi
      obtain ⟨y, hy, r⟩ := h1 x (List.mem_of_getElem? hx)
      exact ⟨y, hy, hy, x, e, r⟩
    · obtain ⟨x, hx, r⟩ := h2 y hy
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
      have hi' : i < ws.length := hl ▸ hi
      obtain ⟨z, hz, e⟩ := hat i ws[i] (List.getElem?_eq_getElem hi')
      rw [List.getElem?_eq_getElem hi] at hz; cases hz
      exact ⟨ws[i], List.getElem_mem hi', hy, _, e, r⟩
  | bag e =>
    have e' := (veq_ev hR ha).1 e
    obtain ⟨u, ws, rfl, -⟩ := (Equivalent.eqv_iff _ _).1 ha
    exact .bag e'
  | map e =>
    have e' := (veq_ev hR ha).1 e
    obtain ⟨_, _, _, _, rfl, -⟩ := (Equivalent.eqv_iff _ _).1 ha
    exact .map e'

end

/-! ## The least member of a class of `XEq` -/

/-- `x` is a member of the class of `a` under `XEq`, a value of the shape of a sort, and none is
smaller. -/
def LeastX (O : Oracle) (P : Program) (F : Id → List Ty → Option (List Shape))
    (Rep : Id → List Ty → Value → Prop) (a x : Value) : Prop :=
  ∃ s tps, HasX O P F Rep (.adt s tps) a ∧ HasX O P F Rep (.adt s tps) x ∧ XEq O P a x ∧
    ∀ y, HasX O P F Rep (.adt s tps) y → XEq O P a y → sizeOf x ≤ sizeOf y

/-- A chosen member of the class of a value under `XEq`, of the least size, and the member that closures capture
in place of a value (`capRep`). -/
noncomputable def leastX (O : Oracle) (P : Program) (F : Id → List Ty → Option (List Shape))
    (Rep : Id → List Ty → Value → Prop) (a : Value) : Value :=
  withCaps (capRep O P F Rep) (fun a => Classical.epsilon (LeastX O P F Rep a)) a

/-- `ch` chooses the least members of the classes of the values of the shapes of sorts (`leastX`), and those
that closures capture (`capRep`). It may choose any member of the classes of other values. -/
def AgreesX (O : Oracle) (P : Program) (F : Id → List Ty → Option (List Shape))
    (Rep : Id → List Ty → Value → Prop) (ch : Value → Value) : Prop :=
  (∀ s tps a, HasX O P F Rep (.adt s tps) a → ch a = leastX O P F Rep a) ∧
    ∀ v, ch (.TupleV [v]) = .TupleV [capRep O P F Rep v]

theorem agreesX_leastX {O : Oracle} {P : Program} {F : Id → List Ty → Option (List Shape)}
    {Rep : Id → List Ty → Value → Prop} : AgreesX O P F Rep (leastX O P F Rep) :=
  ⟨fun _ _ _ _ => rfl, fun _ => rfl⟩

section
variable {O : Oracle} {Ps : Program} {F : Id → List Ty → Option (List Shape)}
  {Rep : Id → List Ty → Value → Prop}

/-- A value has the shape of the values of one sort at most. -/
theorem hasX_adt_unique {s s' : Id} {tps tps' : List Ty} {v : Value}
    (h : HasX O Ps F Rep (.adt s tps) v) (h' : HasX O Ps F Rep (.adt s' tps') v) :
    s = s' ∧ tps = tps' := by
  cases h with
  | adt h1 => cases h' with
    | adt h2 => rw [h1] at h2; cases h2; exact ⟨rfl, rfl⟩
    | quot h2 => rw [h1] at h2; cases h2; exact ⟨rfl, rfl⟩
  | quot h1 => cases h' with
    | adt h2 => rw [h1] at h2; cases h2; exact ⟨rfl, rfl⟩
    | quot h2 => rw [h1] at h2; cases h2; exact ⟨rfl, rfl⟩

theorem leastX_adt {s : Id} {tps : List Ty} {a : Value} (ha : HasX O Ps F Rep (.adt s tps) a) :
    leastX O Ps F Rep a = Classical.epsilon (LeastX O Ps F Rep a) := by cases ha <;> rfl

variable (hO : O.Sound) (hL : GLaws O Ps Rep)
include hO hL

theorem leastX_spec {s : Id} {tps : List Ty} {a : Value} (ha : HasX O Ps F Rep (.adt s tps) a) :
    LeastX O Ps F Rep a (leastX O Ps F Rep a) := by
  rw [leastX_adt ha]
  refine Classical.epsilon_spec (p := LeastX O Ps F Rep a) ?_
  have ex : ∀ n x, sizeOf x ≤ n → HasX O Ps F Rep (.adt s tps) x → XEq O Ps a x →
      ∃ z, LeastX O Ps F Rep a z := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro x hn hx hax
      by_cases h : ∀ y, HasX O Ps F Rep (.adt s tps) y → XEq O Ps a y → sizeOf x ≤ sizeOf y
      · exact ⟨x, s, tps, ha, hx, hax, h⟩
      · obtain ⟨y, h⟩ := Classical.not_forall.1 h
        obtain ⟨hy, h⟩ := Classical.not_imp.1 h
        obtain ⟨hay, h⟩ := Classical.not_imp.1 h
        exact ih (sizeOf y) (by omega) y (Nat.le_refl _) hy hay
  exact ex _ a (Nat.le_refl _) ha (xeq_refl hO hL ha)

/-- The least members are a choice of a member of each class. -/
theorem choiceX_least : ChoiceX O Ps F Rep (leastX O Ps F Rep) where
  mem s tps a ha := by
    obtain ⟨s', tps', h1, h2, h3, -⟩ := leastX_spec hO hL ha
    obtain ⟨rfl, rfl⟩ := hasX_adt_unique ha h1
    exact ⟨h2, h3⟩
  eq s tps a b ha hb h := by
    rw [leastX_adt ha, leastX_adt hb]
    congr 1
    funext x
    have go : ∀ {a b : Value}, HasX O Ps F Rep (.adt s tps) a → HasX O Ps F Rep (.adt s tps) b →
        XEq O Ps a b → LeastX O Ps F Rep a x → LeastX O Ps F Rep b x := by
      rintro a b ha hb h ⟨s', tps', h1, h2, h3, h4⟩
      obtain ⟨rfl, rfl⟩ := hasX_adt_unique ha h1
      exact ⟨s, tps, hb, h2, xeq_trans hO hL hb ha h2 (xeq_symm hO hL ha hb h) h3,
        fun y hy hby => h4 y hy (xeq_trans hO hL ha hb hy h hby)⟩
    exact propext ⟨go ha hb h, go hb ha (xeq_symm hO hL ha hb h)⟩
  code hR hqa hs := by
    intro a b hab
    refine withCaps_ev hab (capRep_ev hR hqa hs) ?_
    congr 1
    funext x
    have go : ∀ {a b : Value}, equiv_value a b = true → LeastX O Ps F Rep a x →
        LeastX O Ps F Rep b x := by
      rintro a b hab ⟨s, tps, h1, h2, h3, h4⟩
      exact ⟨s, tps, hasX_ev hR hs h1 hab, h2, xeq_ev hR hqa h3 hab,
        fun y hy hby => h4 y hy (xeq_ev hR hqa hby (Equivalent.eqv_symm hab))⟩
    exact propext ⟨go hab, go (Equivalent.eqv_symm hab)⟩

/-- The least member of the class of a value of a quotient is no larger than the value. -/
theorem leastX_le {s : Id} {tps : List Ty} {a : Value} (ha : HasX O Ps F Rep (.adt s tps) a) :
    sizeOf (leastX O Ps F Rep a) ≤ sizeOf a := by
  obtain ⟨s', tps', h1, -, -, h4⟩ := leastX_spec hO hL ha
  obtain ⟨rfl, rfl⟩ := hasX_adt_unique ha h1
  exact h4 _ ha (xeq_refl hO hL ha)

end

/-- Two values of a quotient that `value_eq` compares are equal by `XEq` exactly where it finds them
equal. -/
theorem xeq_of_value_eq {O : Oracle} {P : Program} (hO : O.Sound) {c d f : Id} {tps tps' : List Ty}
    {x y : Value} {n : Int} {r : Bool} (hc : sort_equality P c = some f)
    (h : O.value_eq P n (.ADTV c tps [x]) (.ADTV d tps' [y]) = .Ok r) :
    XEq O P (.ADTV c tps [x]) (.ADTV d tps' [y]) ↔ r = true := by
  have hcall := ve_adt_quot' hO.toSoundRest hc h
  constructor
  · intro e
    cases e with
    | quot hc' e =>
      rw [hc] at hc'; cases hc'
      rcases e with ⟨m, hm⟩ | ⟨m, t, env, hm, -⟩
      · cases call_ok_det hO hcall hm; rfl
      · cases call_ok_det hO hcall hm
    | adt hc' => rw [hc] at hc'; cases hc'
    | base hk => simp [baseKind] at hk
  · rintro rfl; exact .quot hc (.inl ⟨n, hcall⟩)

/-! ## Where the equivalences give Booleans, the least members are those of `Veq` -/

section
variable {O : Oracle} {P : Program} {F : Id → List Ty → Option (List Shape)}
  {Rep : Id → List Ty → Value → Prop}

/-- Where the equivalences give Booleans, the representations of a shape are those of `BoolRep`. -/
theorem hasS_boolRep (hB : BoolEqvs O P Rep) {T : Shape} {v : Value} (h : HasS O P F Rep T v) :
    HasS O P F (BoolRep O P Rep) T v := by
  induction h with
  | base h hr_ => exact .base h hr_
  | tuple hl _ ih => exact .tuple hl ih
  | set _ ih => exact .set ih
  | bag _ hd ih => exact .bag ih hd
  | map _ _ _ i1 hC tx ih1 ih2 ih3 => exact .map ih1 ih2 ih3 i1 hC tx
  | adt h1 h2 h3 h4 _ ih => exact .adt h1 h2 h3 h4 ih
  | quot h1 h2 h3 => exact .quot h1 h2 (hB.boolRep h2 h3)

/-- The representations of `BoolRep` are of `Rep`. -/
theorem hasS_of_boolRep {T : Shape} {v : Value} (h : HasS O P F (BoolRep O P Rep) T v) :
    HasS O P F Rep T v := by
  induction h with
  | base h hr_ => exact .base h hr_
  | tuple hl _ ih => exact .tuple hl ih
  | set _ ih => exact .set ih
  | bag _ hd ih => exact .bag ih hd
  | map _ _ _ i1 hC tx ih1 ih2 ih3 => exact .map ih1 ih2 ih3 i1 hC tx
  | adt h1 h2 h3 h4 _ ih => exact .adt h1 h2 h3 h4 ih
  | quot h1 h2 h3 => exact .quot h1 h2 h3.1

/-- A value of a shape of `HasX` has it under `HasS`. -/
theorem hasS_of_hasX {T : Shape} {v : Value} (h : HasX O P F Rep T v) : HasS O P F Rep T v := by
  induction h with
  | base h hr_ => exact .base h hr_
  | tuple hl _ ih => exact .tuple hl ih
  | set _ ih => exact .set ih
  | bag h => exact hasS_of_boolRep h
  | map h => exact hasS_of_boolRep h
  | adt h1 h2 h3 h4 _ ih => exact .adt h1 h2 h3 h4 ih
  | quot h1 h2 h3 => exact .quot h1 h2 h3

/-- A value of a quotient has its shape under `HasX` where it has it under `HasS`. -/
theorem hasX_of_hasS_quot {s c f : Id} {tps tps' : List Ty} {vs : List Value}
    (h : HasS O P F Rep (.adt s tps) (.ADTV c tps' vs)) (hc : sort_equality P c = some f) :
    HasX O P F Rep (.adt s tps) (.ADTV c tps' vs) := by
  cases h with
  | adt _ h2 => rw [hc] at h2; cases h2
  | quot h1 h2 h3 => exact .quot h1 h2 h3

/-- Where the equivalences give Booleans, the least members of the classes of `XEq` are those of
`Veq`. -/
theorem leastX_eq_least (hO : O.Sound) (hL : Laws O P Rep) : leastX O P F Rep = least O P F Rep := by
  have hB := hL.boolEqvs hO
  have hG := hL.glaws hO
  have hx : ∀ {T : Shape} {v : Value}, HasX O P F Rep T v ↔ HasS O P F Rep T v :=
    ⟨hasS_of_hasX, fun h => hasX_of_hasS (hasS_boolRep hB h)⟩
  have he : ∀ {T : Shape} {a b : Value}, HasS O P F Rep T a → HasS O P F Rep T b →
      (XEq O P a b ↔ Veq O P a b true) :=
    fun ha hb => xeq_iff_veq hO hG (hasS_boolRep hB ha) (hasS_boolRep hB hb)
  funext a
  unfold leastX least
  congr 1
  funext a
  congr 1
  funext x
  apply propext
  constructor
  · rintro ⟨s, tps, h1, h2, h3, h4⟩
    have h1' := hx.1 h1
    exact ⟨s, tps, h1', hx.1 h2, (he h1' (hx.1 h2)).1 h3,
      fun y hy hay => h4 y (hx.2 hy) ((he h1' hy).2 hay)⟩
  · rintro ⟨s, tps, h1, h2, h3, h4⟩
    exact ⟨s, tps, hx.2 h1, hx.2 h2, (he h1 h2).2 h3,
      fun y hy hay => h4 y (hx.1 hy) ((he h1 (hx.1 hy)).1 hay)⟩

end

section
variable {O : Oracle} {Ps : Program} {F : Id → List Ty → Option (List Shape)}
  {Rep : Id → List Ty → Value → Prop} {RK : Ty → Ty → Prop} {K : Id → Option Id}
  {RS : Id → List Ty → Option Shape} {J : Value → Value → Prop}

/-- Every value of a shape is lowered, where the constructors of the program are, and the
representations without a shape. The elements of bags and the keys and values of maps have shapes of
`HasS` on `BoolRep`, which are shapes of `HasX`. -/
theorem lowQX_exists (hO : O.Sound) (hL : GLaws O Ps Rep)
    (hK : ∀ c s, ctorSort Ps c = some s → ∃ c', K c = some c')
    (hRS : ∀ f tps T x, RS f tps = some T → Rep f tps x → HasX O Ps F Rep T x)
    (hJ : ∀ f tps x, RS f tps = none → Rep f tps x → ∃ x', J x x')
    (hM : ∀ {kt : Ty} {A B : Shape} {v : Value}, HasX O Ps F Rep (.map kt A B) v →
      ∀ {a b xs d}, v = .MapV a b xs d → ∃ a', RK a a') :
    ∀ (N : Nat) (T : Shape) (a : Value), sizeOf a < N → HasX O Ps F Rep T a →
      ∃ a', Lows Ps RK K (LowQ Ps RK K (leastX O Ps F Rep) RS J) a a'
  | 0, _, _, h, _ => absurd h (Nat.not_lt_zero _)
  | N + 1, T, a, sa, ha => by
    have ih := lowQX_exists hO hL hK hRS hJ hM N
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
    | @bag S _ h0 =>
      cases h0 with
      | @bag _ b xs h _ =>
        obtain ⟨ps, hps, hp⟩ := exists_pairs (xs := xs)
          (R := fun e (e' : BagEntry) => ∃ x x' n, e = .BagEntry x n ∧ e' = .BagEntry x' n ∧
            Lows Ps RK K (LowQ Ps RK K (leastX O Ps F Rep) RS J) x x')
          fun e he => by
            obtain ⟨x, n⟩ := e
            obtain ⟨x', hx'⟩ := ih S x (Nat.lt_of_lt_of_le (size_bag he) (Nat.le_of_lt_succ sa))
              (hasX_of_hasS (h x n he))
            exact ⟨_, x, x', n, rfl, rfl, hx'⟩
        obtain ⟨qs, hq, hr⟩ : ∃ qs : List ((Value × Value) × Int), bagL qs = xs ∧
            ∀ q ∈ qs, Lows Ps RK K (LowQ Ps RK K (leastX O Ps F Rep) RS J) q.1.1 q.1.2 := by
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
    | @map kt0 A B _ h0 =>
      cases h0 with
      | @map _ _ _ kt vt xs d hk hv hd i1 hC tx =>
        obtain ⟨kt', hfree⟩ := hM hA rfl
        obtain ⟨ps, hps, hp⟩ := exists_pairs (xs := xs)
          (R := fun e (e' : MapEntry) => ∃ x x' w w', e = .MapEntry x w ∧ e' = .MapEntry x' w' ∧
            Lows Ps RK K (LowQ Ps RK K (leastX O Ps F Rep) RS J) x x' ∧
            Lows Ps RK K (LowQ Ps RK K (leastX O Ps F Rep) RS J) w w')
          fun e he => by
            obtain ⟨x, w⟩ := e
            obtain ⟨x', hx'⟩ := ih A x
              (Nat.lt_of_lt_of_le (size_map_key he) (Nat.le_of_lt_succ sa)) (hasX_of_hasS (hk x w he))
            obtain ⟨w', hw'⟩ := ih B w
              (Nat.lt_of_lt_of_le (size_map_val he) (Nat.le_of_lt_succ sa)) (hasX_of_hasS (hv x w he))
            exact ⟨_, x, x', w, w', rfl, rfl, hx', hw'⟩
        obtain ⟨d', hd'⟩ := ih B d (Nat.lt_of_lt_of_le size_map_default (Nat.le_of_lt_succ sa))
          (hasX_of_hasS hd)
        obtain ⟨qs, hq, h1, h2⟩ : ∃ qs : List ((Value × Value) × (Value × Value)), mapL qs = xs ∧
            (∀ q ∈ qs, Lows Ps RK K (LowQ Ps RK K (leastX O Ps F Rep) RS J) q.1.1 q.1.2) ∧
            ∀ q ∈ qs, Lows Ps RK K (LowQ Ps RK K (leastX O Ps F Rep) RS J) q.2.1 q.2.2 := by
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
      obtain ⟨s', tps', h1, h2, -, h4⟩ := leastX_spec hO hL hA
      obtain ⟨rfl, rfl⟩ := hasX_adt_unique hA h1
      have hle := h4 _ hA (xeq_refl hO hL hA)
      generalize hl : leastX O Ps F Rep (.ADTV c tps [x]) = l at h2 hle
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

end

end Inox.Quotient
